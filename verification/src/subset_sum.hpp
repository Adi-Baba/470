#ifndef SUBSET_SUM_HPP
#define SUBSET_SUM_HPP

#include <vector>
#include <cstdint>
#include <algorithm>

// AUDIT FIX (2026-12-27): the previous version returned `true` whenever
// target >= 10^7 ("Target too large for demo DP array"), which made
// main.cpp's "Verified: N is pseudoperfect" vacuous for the demo chain
// (excess ~2.56e8). This version computes the exact subset-sum bitset
// (word-level shift-or) for any target; memory is target/8 bytes.
// No silent caps: if allocation is infeasible the caller sees bad_alloc,
// never a fabricated `true`.

namespace dp {

    bool is_subset_sum(const std::vector<uint64_t>& elements, uint64_t target) {
        if (target == 0) return true;
        const size_t words = static_cast<size_t>(target / 64 + 1);
        std::vector<uint64_t> bits(words, 0);
        bits[0] = 1ULL;
        for (uint64_t el : elements) {
            if (el == 0 || el > target) continue;
            const size_t word_shift = static_cast<size_t>(el / 64);
            const unsigned bit_shift = static_cast<unsigned>(el % 64);
            for (size_t i = words; i-- > 0; ) {
                uint64_t val = 0;
                if (i >= word_shift) {
                    val = bits[i - word_shift] << bit_shift;
                    if (bit_shift && i - word_shift > 0)
                        val |= bits[i - word_shift - 1] >> (64 - bit_shift);
                }
                bits[i] |= val;
            }
        }
        return (bits[target / 64] >> (target % 64)) & 1ULL;
    }
}

#endif // SUBSET_SUM_HPP
