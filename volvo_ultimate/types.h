#pragma once
#include <Arduino.h>

struct Attempt {
  uint32_t gap;
  uint32_t rtt;
  bool unlocked;
  uint8_t reply[8];
  uint32_t id;
  bool got;
};

struct Cand {
  uint8_t value;
  uint32_t score;
};
