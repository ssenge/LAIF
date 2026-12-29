/* C11. code has rows [opcode, argument, indexed], in isa.OPS order.
   s holds pc, a, x, halted, mem[0], ..., mem[M]. mem[0] is unused.
   Inputs satisfy the ISA bounds. Returns instructions retired, or -1 on
   invalid execution. HLT retires once. */
#include <stdint.h>
#include <string.h>

enum { LDA, STA, ADD, SUB, LDI, ADI, JMP, JN, JZ, TAX, TXA, HLT };
#define B (INT64_C(1) << 40)

int64_t simulate(const int64_t *code, int64_t P, int64_t *s, int64_t M, int64_t limit) {
    int64_t pc = s[0], a = s[1], x = s[2], *mem = s + 4;
    int64_t count = 0;
    if (s[3]) return 0;
    if (pc < 0 || pc >= P) return -1;
    while (count < limit) {
        const int64_t *ins = code + 3 * pc;
        int64_t op = ins[0], k = ins[1];
        if (op <= SUB) {
            if (ins[2]) k += x;
            if (k < 1 || k > M) return -1;
        }
        ++pc;
        ++count;
        switch (op) {
            case LDA: a = mem[k]; break;
            case STA: mem[k] = a; break;
            case ADD: a += mem[k]; break;
            case SUB: a -= mem[k]; break;
            case LDI: a = k; break;
            case ADI: a += k; break;
            case JMP: pc = k; break;
            case JN: if (a < 0) pc = k; break;
            case JZ: if (a == 0) pc = k; break;
            case TAX: x = a; break;
            case TXA: a = x; break;
            case HLT: --pc; s[3] = 1; goto done;
            default: return -1;
        }
        if (a <= -B || a >= B || pc < 0 || pc >= P) return -1;
    }
done:
    s[0] = pc;
    s[1] = a;
    s[2] = x;
    return count;
}

/* Include reset costs, exclude Python per-step overhead in the benchmark. */
int64_t repeat(const int64_t *code, int64_t P, int64_t *s, int64_t M,
               int64_t limit, const int64_t *start, int64_t reps) {
    int64_t total = 0;
    for (int64_t i = 0; i < reps; ++i) {
        memcpy(s, start, (M + 5) * sizeof(*s));
        int64_t n = simulate(code, P, s, M, limit);
        if (n < 0) return -1;
        total += n;
    }
    return total;
}
