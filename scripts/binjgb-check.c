/* Lane 3 cross-emulator observer: run the Sloprove move ROM under binjgb
 * (independent SM83 emulator, headless) with WRAM injection, mirroring the
 * PyBoy checks. Usage: binjgb-check <rom.gb> <min> <max> <step> [--assert]
 * Default mode records diagnostics, even when ROM/spec values differ.
 * --assert exits 2 if a row does not observe one update or ROM/spec parity.
 * Malformed or out-of-domain input rows fail in either mode (exit 2).
 * Reads cases from stdin: "x0 left right" per line (left/right 0/1).
 * Prints: x0 L R -> rom spec counter_delta
 * Declares emulator_read_mem/write_mem here: they exist in emulator.c
 * (wasm exports) but are not in the public headers.
 *
 * Build (binjgb source tree required, no SDL needed for this harness):
 *   git clone https://github.com/binji/binjgb.git
 *   git -C binjgb checkout --detach 666cb0c8cd52b9a34fcea8f4b3ff00f26dcba447
 *   gcc -O2 -I<binjgb>/src binjgb-check.c <binjgb>/src/emulator.c \
 *       <binjgb>/src/memory.c <binjgb>/src/common.c <binjgb>/src/joypad.c \
 *       <binjgb>/src/options.c -lm -o binjgb-check
 * Run:
 *   printf '254 0 1\n255 0 1\n' | ./binjgb-check <rom.gb> 0 100 2
 * Notes: the harness waits for the ROM's update counter (WRAM 0xC001) to
 * advance exactly +1 per case (quarter-frame steps), because a fixed single
 * frame can straddle VBlank and capture 0 updates. It also enables
 * allow_simulataneous_dpad_opposites, which binjgb disables by default;
 * without it, a both-pressed case is misread as a single direction. */
#include <stdio.h>
#include <errno.h>
#include <ctype.h>
#include <stdlib.h>
#include <string.h>
#include "common.h"
#include "emulator.h"
#include "joypad.h"

u8 emulator_read_mem(Emulator*, u16);
void emulator_write_mem(Emulator*, u16, u8);

static int spec(int x, int left, int right, int mn, int mx, int step) {
  int v = x + step * (right - left);
  if (v < mn) v = mn;
  if (v > mx) v = mx;
  return v;
}

static int read_value(const char **cursor, int min, int max, int *out) {
  char *end;
  errno = 0;
  long n = strtol(*cursor, &end, 10);
  if (end == *cursor || errno || n < min || n > max ||
      (*end && !isspace((unsigned char)*end))) return 0;
  *cursor = end;
  *out = (int)n;
  return 1;
}

static int at_end(const char *p) {
  while (isspace((unsigned char)*p)) p++;
  return *p == '\0';
}

static int byte_arg(const char *s, int min, int *out) {
  return read_value(&s, min, 255, out) && at_end(s);
}

static int counter_delta(int before, int after) {
  return (after + 256 - before) % 256;
}

int main(int argc, char** argv) {
  if (argc < 5 || argc > 6 || (argc == 6 && strcmp(argv[5], "--assert"))) {
    fprintf(stderr, "usage: %s rom min max step [--assert]\n", argv[0]); return 1;
  }
  const char* rom_path = argv[1];
  const int assert_mode = argc == 6;
  int mn, mx, step;
  if (!byte_arg(argv[2], 0, &mn) || !byte_arg(argv[3], 0, &mx) ||
      !byte_arg(argv[4], 1, &step) || mn > mx) {
    fprintf(stderr, "invalid config: expected 0 <= min <= max <= 255, 1 <= step <= 255\n");
    return 1;
  }
  FileData rom;
  if (!SUCCESS(file_read(rom_path, &rom))) { fprintf(stderr, "cannot read rom\n"); return 1; }
  EmulatorInit init;
  memset(&init, 0, sizeof(init));
  init.rom = rom;
  init.audio_frequency = 44100;
  init.audio_frames = 8820;
  init.random_seed = 0xcabba6e5;
  Emulator* e = emulator_new(&init);
  if (!e) { fprintf(stderr, "emulator_new failed\n"); return 1; }
  { EmulatorConfig cfg = emulator_get_config(e);
    cfg.allow_simulataneous_dpad_opposites = TRUE;
    emulator_set_config(e, &cfg); }

  /* Warm up: boot ROM + game start (~60 frames). */
  emulator_run_until(e, emulator_get_ticks(e) + 70 * PPU_FRAME_TICKS);

  char line[128];
  int row = 0, samples = 0, failed = 0;
  while (fgets(line, sizeof(line), stdin)) {
    const char *p = line;
    int x0, left, right;
    row++;
    if (strlen(line) == sizeof(line) - 1 && line[sizeof(line) - 2] != '\n') {
      fprintf(stderr, "row %d: input line too long\n", row);
      failed = 1;
      break;
    }
    if (at_end(p)) continue;
    if (!read_value(&p, 0, 255, &x0) || !read_value(&p, 0, 1, &left) ||
        !read_value(&p, 0, 1, &right) || !at_end(p)) {
      fprintf(stderr, "row %d: expected x in 0..255 and left/right in 0..1\n", row);
      failed = 1;
      break;
    }
    samples++;
    emulator_write_mem(e, 0xC000, (u8)x0);
    int c0 = emulator_read_mem(e, 0xC001);
    JoypadButtons b;
    memset(&b, 0, sizeof(b));
    b.right = right ? TRUE : FALSE;
    b.left = left ? TRUE : FALSE;
    emulator_set_joypad_buttons(e, &b);
    /* Run in quarter-frame steps until the ROM processes exactly one
     * update (counter +1); a fixed single frame can straddle VBlank and
     * capture 0 updates depending on phase. */
    int guard = 0;
    while (counter_delta(c0, emulator_read_mem(e, 0xC001)) == 0 && guard < 12) {
      emulator_run_until(e, emulator_get_ticks(e) + PPU_FRAME_TICKS / 4);
      guard++;
    }
    int got = emulator_read_mem(e, 0xC000);
    int dcnt = counter_delta(c0, emulator_read_mem(e, 0xC001));
    memset(&b, 0, sizeof(b));
    emulator_set_joypad_buttons(e, &b);
    emulator_run_until(e, emulator_get_ticks(e) + PPU_FRAME_TICKS);
    int expected = spec(x0, left, right, mn, mx, step);
    printf("x=%d L=%d R=%d -> rom=%d spec=%d dcnt=%d\n",
           x0, left, right, got, expected, dcnt);
    fflush(stdout);
    if (assert_mode && (dcnt != 1 || got != expected)) {
      fprintf(stderr, "row %d: expected one update and ROM/spec parity\n", row);
      failed = 1;
    }
  }
  if (ferror(stdin) || (assert_mode && samples == 0)) failed = 1;
  emulator_delete(e);
  return failed ? 2 : 0;
}
