#include "emulator.h"
#include <emscripten.h>
#include <stdlib.h>
#include <string.h>
#define API EMSCRIPTEN_KEEPALIVE
typedef int (*Transform)(int);
static Transform slots[768];
static Emulator* gb;
static FileData save;
static Ticks until;
static unsigned hits, simplified, mode;
static unsigned char changed[768];
API void install(int id,Transform fn,int folded) {
  if((unsigned)id < 768){slots[id]=fn;changed[id]=folded;}
}
API int stats(int slot) {return slot ? simplified : hits;}
API void specialize(int yes) {mode=yes;}
int slp_logic(int id,int x,int imm) {
  int key=id*256+imm;
  if(mode && slots[key]){
    hits++; simplified+=changed[key];
    return slots[key](x);
  }
  return id==0?(x&imm):id==1?(x^imm):(x|imm);
}
API unsigned char* reserve_rom(unsigned size){
  return (size<=8388608 && size>=32768 && size%16384==0)?malloc(size):NULL;
}
API int start_rom(unsigned char* rom,unsigned n) {
  EmulatorInit init={0};
  init.rom.data=rom; init.rom.size=n;
  init.audio_frequency=44100; init.audio_frames=4096; init.random_seed=42;
  gb=emulator_new(&init);
  if (!gb) return 0;
  until=emulator_get_ticks(gb);
  emulator_init_ext_ram_file_data(gb,&save);
  return 1;
}
API int ram_size(void){return save.size;}
API void* ram(int write){
  if(!save.size)return NULL;
  if(write)emulator_read_ext_ram(gb,&save);
  else emulator_write_ext_ram(gb,&save);
  return save.data;
}
static unsigned char sound[16384];
static int soundSize;
API int audio_size(void){return soundSize;}
API unsigned char* samples(void){return sound;}
API void *frame(int keys){
  JoypadButtons b={!!(keys&8),!!(keys&4),!!(keys&2),!!(keys&1),
                   !!(keys&128),!!(keys&64),!!(keys&32),!!(keys&16)};
  emulator_set_joypad_buttons(gb,&b);
  AudioBuffer* a=emulator_get_audio_buffer(gb);
  until+=PPU_FRAME_TICKS;
  soundSize=0;
  for(int i=0;i<12 && emulator_get_ticks(gb)<until;i++){
    unsigned ev=emulator_run_until(gb,until);
    if(ev & (EMULATOR_EVENT_INVALID_OPCODE|EMULATOR_EVENT_BREAKPOINT))return NULL;
    if(ev & EMULATOR_EVENT_AUDIO_BUFFER_FULL){
      soundSize=a->position-a->data;
      if(soundSize<0 || soundSize>16384)return NULL;
      memcpy(sound,a->data,soundSize);
    }
  }
  if(emulator_get_ticks(gb)<until)return NULL;
  return emulator_get_frame_buffer(gb);
}
