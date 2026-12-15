"""Original Crossing v1 GBA game. Build the fixed template without a toolchain."""

import struct


BOARD = 0x300
SIZE = 1024
ENTRY = 0xC0


def program():
    # ARM state, little endian. Branches and literal loads see PC two words ahead.
    words = []
    labels = {}
    jumps = {}
    literals = {}

    def label(name):
        labels[name] = len(words)

    def branch(name, condition=0xE):
        jumps[len(words)] = name
        words.append(condition << 28 | 0x0A000000)

    def load(register, value, condition=0xE):
        literals[len(words)] = value
        words.append(condition << 28 | 0x059F0000 | register << 12)

    eq, ne, hs = 0, 1, 2
    emit = words.append
    load(8, 0x08000000 + BOARD + 2)  # cell array
    load(11, 0x04000130)            # KEYINPUT
    emit(0xE3A00301)                 # mov r0, #0x04000000
    load(1, 0x0403)                  # mode 3, BG2
    emit(0xE1C010B0)                 # strh r1, [r0]
    emit(0xE558A001)                 # ldrb r10, [r8, #-1]  goal
    label("restart")
    emit(0xE5589002)                 # ldrb r9, [r8, #-2]   player

    # Draw 18x18 squares on a 20-pixel grid centered in 240x160.
    label("draw")
    load(4, 0x06000000 + 2 * (240 + 41))
    emit(0xE3A00000)                 # mov r0, #0  cell number
    label("tile")
    emit(0xE7D81000)                 # ldrb r1, [r8, r0]
    emit(0xE3510000)                 # cmp r1, #0
    load(1, 0x24C3, eq)              # navy floor
    load(1, 0x5A6F, ne)              # slate wall
    emit(0xE150000A)                 # cmp r0, r10
    load(1, 0x3FE3, eq)              # mint goal
    emit(0xE1500009)                 # cmp r0, r9
    load(1, 0x25FF, eq)              # amber player
    emit(0x0159000A)                 # cmpeq r9, r10
    load(1, 0x7FFF, eq)              # white on win
    emit(0xE1A05004)                 # mov r5, r4
    emit(0xE3A02012)                 # mov r2, #18
    label("row")
    emit(0xE3A03012)                 # mov r3, #18
    label("pixel")
    emit(0xE0C510B2)                 # strh r1, [r5], #2
    emit(0xE2533001)                 # subs r3, r3, #1
    branch("pixel", ne)
    emit(0xE2855F6F)                 # add r5, r5, #444
    emit(0xE2522001)                 # subs r2, r2, #1
    branch("row", ne)
    emit(0xE2844028)                 # add r4, r4, #40
    emit(0xE2800001)                 # add r0, r0, #1
    emit(0xE3100007)                 # tst r0, #7
    emit(0x02844D91)                 # addeq r4, r4, #9280
    emit(0xE3500040)                 # cmp r0, #64
    branch("tile", ne)

    # One step per press. Require release even after a blocked move.
    label("release")
    emit(0xE1DB00B0)                 # ldrh r0, [r11]
    emit(0xE20000F8)                 # and r0, r0, #0xf8
    emit(0xE35000F8)                 # cmp r0, #0xf8
    branch("release", ne)
    label("press")
    emit(0xE1DB00B0)                 # ldrh r0, [r11]
    emit(0xE20000F8)                 # and r0, r0, #0xf8
    emit(0xE23000F8)                 # eors r0, r0, #0xf8 (active low)
    branch("press", eq)
    emit(0xE3500008)                 # cmp r0, #8  Start
    branch("restart", eq)
    emit(0xE159000A)                 # cmp r9, r10
    branch("release", eq)
    emit(0xE2092007)                 # and r2, r9, #7  column
    emit(0xE1A01009)                 # mov r1, r9  candidate
    emit(0xE3500010)                 # cmp r0, #16  right
    emit(0x02891001)                 # addeq r1, r9, #1
    emit(0x03520007)                 # cmpeq r2, #7
    branch("release", eq)
    emit(0xE3500020)                 # cmp r0, #32  left
    emit(0x02491001)                 # subeq r1, r9, #1
    emit(0x03520000)                 # cmpeq r2, #0
    branch("release", eq)
    emit(0xE3500040)                 # cmp r0, #64  up
    emit(0x02491008)                 # subeq r1, r9, #8
    emit(0xE3500080)                 # cmp r0, #128 down
    emit(0x02891008)                 # addeq r1, r9, #8
    emit(0xE3510040)                 # cmp r1, #64  unsigned catches underflow too
    branch("release", hs)
    emit(0xE7D82001)                 # ldrb r2, [r8, r1]
    emit(0xE3520000)                 # cmp r2, #0
    branch("release", ne)
    emit(0xE1A09001)                 # mov r9, r1
    branch("draw")

    for index, name in jumps.items():
        words[index] |= (labels[name] - index - 2) & 0xFFFFFF
    for index, value in literals.items():
        words[index] |= 4 * (len(words) - index - 2)
        words.append(value)
    return struct.pack(f"<{len(words)}I", *words)


def template():
    rom = bytearray(SIZE)
    # Leave the logo region blank. This targets direct cartridge entry only.
    struct.pack_into("<I", rom, 0, 0xEA000000 | (ENTRY - 8) // 4)
    rom[0xA0:0xAC] = b"CROSSING    "
    rom[0xAC:0xB3] = b"CRSE00\x96"
    rom[0xBC] = 1
    rom[0xBD] = (-0x19 - sum(rom[0xA0:0xBD])) & 255
    code = program()
    if ENTRY + len(code) > BOARD - 8:
        raise RuntimeError("game exceeds template space")
    rom[ENTRY:ENTRY + len(code)] = code
    rom[BOARD - 8:BOARD] = b"BOARD\x01\x08\x08"
    return bytes(rom)
