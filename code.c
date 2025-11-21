// solve_custom_bigint.c
// Self-contained C implementation: manual JSON parsing + custom BigInt + Rational + gaussian elimination
// Compile: gcc -O2 -std=c11 -o solve_custom_bigint solve_custom_bigint.c

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdint.h>

/*
 BigInt representation:
 - sign: +1 or -1 (0 represented as sign=1 and len=0 or digits all zero)
 - digits: little-endian array of uint32_t limbs, each limb stores base BASE (1e9)
*/
#define BASE 1000000000u
#define BASE_DIGS 9

typedef struct {
    int sign; // +1 or -1
    size_t len;
    uint32_t *d; // little-endian limbs
} BigInt;

void bigint_free(BigInt *a) {
    if (!a) return;
    free(a->d);
    a->d = NULL;
    a->len = 0;
    a->sign = 1;
}

BigInt bigint_zero() {
    BigInt r;
    r.sign = 1;
    r.len = 0;
    r.d = NULL;
    return r;
}

BigInt bigint_from_uint64(uint64_t v) {
    BigInt r;
    if (v == 0) {
        r.sign = 1; r.len = 0; r.d = NULL;
        return r;
    }
    r.sign = 1;
    r.d = malloc(sizeof(uint32_t) * 3);
    r.len = 0;
    while (v) {
        r.d[r.len++] = (uint32_t)(v % BASE);
        v /= BASE;
    }
    return r;
}

BigInt bigint_copy(const BigInt *a) {
    BigInt r;
    r.sign = a->sign;
    r.len = a->len;
    if (r.len) {
        r.d = malloc(sizeof(uint32_t) * r.len);
        memcpy(r.d, a->d, sizeof(uint32_t) * r.len);
    } else r.d = NULL;
    return r;
}

void trim(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 0) {
        free(a->d);
        a->d = NULL;
        a->sign = 1; // zero normalized
    } else {
        // nothing
    }
}

// compare absolute values
int cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (size_t i = a->len; i-- > 0;) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

int bigint_cmp(const BigInt *a, const BigInt *b) {
    if (a->len == 0 && b->len == 0) return 0;
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    int s = (a->sign == 1) ? 1 : -1;
    return s * cmp_abs(a, b);
}

// a = |a| + |b|, sign not set here
BigInt add_abs(const BigInt *a, const BigInt *b) {
    size_t n = (a->len > b->len) ? a->len : b->len;
    BigInt r;
    r.d = calloc(n + 1, sizeof(uint32_t));
    r.len = 0;
    uint64_t carry = 0;
    for (size_t i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t s = av + bv + carry;
        r.d[i] = (uint32_t)(s % BASE);
        carry = s / BASE;
        r.len++;
    }
    if (carry) {
        r.d[r.len++] = (uint32_t)carry;
    }
    trim(&r);
    return r;
}

// assume |a| >= |b|, compute |a| - |b|
BigInt sub_abs(const BigInt *a, const BigInt *b) {
    BigInt r;
    r.d = calloc(a->len, sizeof(uint32_t));
    r.len = a->len;
    int64_t carry = 0;
    for (size_t i = 0; i < a->len; ++i) {
        int64_t av = a->d[i];
        int64_t bv = (i < b->len) ? b->d[i] : 0;
        int64_t cur = av - bv - carry;
        if (cur < 0) {
            cur += BASE;
            carry = 1;
        } else carry = 0;
        r.d[i] = (uint32_t)cur;
    }
    trim(&r);
    return r;
}

BigInt bigint_add(const BigInt *a, const BigInt *b) {
    if (a->len == 0) return bigint_copy(b);
    if (b->len == 0) return bigint_copy(a);
    BigInt r;
    if (a->sign == b->sign) {
        r = add_abs(a, b);
        r.sign = a->sign;
    } else {
        int cmp = cmp_abs(a, b);
        if (cmp == 0) {
            r = bigint_zero();
        } else if (cmp > 0) {
            r = sub_abs(a, b);
            r.sign = a->sign;
        } else {
            r = sub_abs(b, a);
            r.sign = b->sign;
        }
    }
    return r;
}

BigInt bigint_sub(const BigInt *a, const BigInt *b) {
    BigInt nb = bigint_copy(b);
    nb.sign = -nb.sign;
    BigInt r = bigint_add(a, &nb);
    bigint_free(&nb);
    return r;
}

// multiplication (schoolbook)
BigInt bigint_mul(const BigInt *a, const BigInt *b) {
    if (a->len == 0 || b->len == 0) return bigint_zero();
    BigInt r;
    r.len = a->len + b->len;
    r.sign = a->sign * b->sign;
    r.d = calloc(r.len, sizeof(uint32_t));
    for (size_t i = 0; i < a->len; ++i) {
        uint64_t carry = 0;
        for (size_t j = 0; j < b->len || carry; ++j) {
            uint64_t cur = r.d[i + j] + carry + (uint64_t)a->d[i] * (uint64_t)(j < b->len ? b->d[j] : 0);
            r.d[i + j] = (uint32_t)(cur % BASE);
            carry = cur / BASE;
        }
    }
    trim(&r);
    return r;
}

// multiply by small (uint32_t)
BigInt bigint_mul_small(const BigInt *a, uint32_t m) {
    if (m == 0 || a->len == 0) return bigint_zero();
    BigInt r;
    r.d = calloc(a->len + 1, sizeof(uint32_t));
    r.len = a->len;
    r.sign = a->sign;
    uint64_t carry = 0;
    for (size_t i = 0; i < a->len; ++i) {
        uint64_t cur = (uint64_t)a->d[i] * m + carry;
        r.d[i] = (uint32_t)(cur % BASE);
        carry = cur / BASE;
    }
    if (carry) r.d[r.len++] = (uint32_t)carry;
    trim(&r);
    return r;
}

// add small (assumes m < BASE)
BigInt bigint_add_small(const BigInt *a, uint32_t m) {
    BigInt b = bigint_from_uint64(m);
    BigInt r = bigint_add(a, &b);
    bigint_free(&b);
    return r;
}

// compare absolute and return 1 if even etc.
int bigint_is_zero(const BigInt *a) { return a->len == 0; }

// shift right by 1 bit (divide by 2) - used in binary gcd
BigInt bigint_shr1(const BigInt *a) {
    if (a->len == 0) return bigint_zero();
    BigInt r = bigint_copy(a);
    uint64_t carry = 0;
    for (size_t i = r.len; i-- > 0;) {
        uint64_t cur = r.d[i] + carry * BASE;
        r.d[i] = (uint32_t)(cur / 2);
        carry = cur % 2;
    }
    trim(&r);
    return r;
}

// test even: check least significant limb parity
int bigint_is_even(const BigInt *a) {
    if (a->len == 0) return 1;
    return (a->d[0] % 2) == 0;
}

// absolute value
BigInt bigint_abs(const BigInt *a) {
    BigInt r = bigint_copy(a);
    r.sign = 1;
    return r;
}

// subtraction assuming |a| >= |b| already implemented as sub_abs

// binary gcd (Stein's algorithm) using only shifts and subtractions
BigInt bigint_gcd(BigInt u_in, BigInt v_in) {
    // Use copies because we'll mutate
    BigInt u = bigint_abs(&u_in);
    BigInt v = bigint_abs(&v_in);
    if (bigint_is_zero(&u)) { bigint_free(&u); return v; }
    if (bigint_is_zero(&v)) { bigint_free(&v); return u; }

    // count common factors of 2
    int shift = 0;
    while (bigint_is_even(&u) && bigint_is_even(&v)) {
        BigInt tu = bigint_shr1(&u); bigint_free(&u); u = tu;
        BigInt tv = bigint_shr1(&v); bigint_free(&v); v = tv;
        shift++;
    }
    while (bigint_is_even(&u)) { BigInt tu = bigint_shr1(&u); bigint_free(&u); u = tu; }
    while (!bigint_is_zero(&v)) {
        while (bigint_is_even(&v)) { BigInt tv = bigint_shr1(&v); bigint_free(&v); v = tv; }
        // now u and v are odd
        int cmp = cmp_abs(&u, &v);
        if (cmp > 0) {
            // swap u and v
            BigInt t = u; u = v; v = t;
        }
        // v = v - u (v >= u)
        BigInt nv = sub_abs(&v, &u);
        bigint_free(&v);
        v = nv;
    }
    // restore common factors of 2
    for (int i = 0; i < shift; ++i) {
        // multiply u by 2
        BigInt one = bigint_from_uint64(2);
        BigInt tmp = bigint_mul(&u, &one);
        bigint_free(&u);
        bigint_free(&one);
        u = tmp;
    }
    // free v (should be zero)
    bigint_free(&v);
    return u; // caller owns
}

// parse decimal string (base 10) into BigInt
BigInt bigint_from_decstr(const char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    int sign = 1;
    if (*s == '-') { sign = -1; s++; }
    else if (*s == '+') s++;
    while (*s == '0') s++;
    if (*s == '\0') return bigint_zero();
    // parse in chunks of BASE_DIGS from end
    size_t len = strlen(s);
    size_t chunks = (len + BASE_DIGS - 1) / BASE_DIGS;
    BigInt r;
    r.sign = sign;
    r.len = 0;
    r.d = calloc(chunks, sizeof(uint32_t));
    size_t pos = len;
    while (pos > 0) {
        size_t start = (pos >= BASE_DIGS) ? pos - BASE_DIGS : 0;
        char tmp[32]; memset(tmp,0,sizeof(tmp));
        strncpy(tmp, s + start, pos - start);
        uint32_t val = (uint32_t) strtoul(tmp, NULL, 10);
        r.d[r.len++] = val;
        if (start == 0) break;
        pos = start;
    }
    trim(&r);
    return r;
}

// convert valueStr in arbitrary base (2..36) to BigInt: acc = acc*base + digit
BigInt bigint_from_base_str(const char *s, int base) {
    // base small (<=36)
    BigInt acc = bigint_zero();
    for (size_t i = 0; s[i]; ++i) {
        char ch = s[i];
        if (isspace((unsigned char)ch)) continue;
        int digit;
        if (ch >= '0' && ch <= '9') digit = ch - '0';
        else if (ch >= 'a' && ch <= 'z') digit = ch - 'a' + 10;
        else if (ch >= 'A' && ch <= 'Z') digit = ch - 'A' + 10;
        else { fprintf(stderr, "Invalid char in value: %c\n", ch); exit(1); }
        if (digit < 0 || digit >= base) { fprintf(stderr, "Digit %c not valid for base %d\n", ch, base); exit(1); }
        // acc = acc * base + digit
        BigInt bbase = bigint_from_uint64((uint64_t)base);
        BigInt tmp = bigint_mul(&acc, &bbase);
        bigint_free(&acc);
        BigInt add = bigint_from_uint64((uint64_t)digit);
        BigInt sum = bigint_add(&tmp, &add);
        bigint_free(&tmp);
        bigint_free(&add);
        bigint_free(&bbase);
        acc = sum;
    }
    return acc;
}

// convert BigInt to decimal string
char *bigint_to_string(const BigInt *a) {
    if (a->len == 0) {
        char *s = malloc(2); strcpy(s, "0"); return s;
    }
    // create a copy we can repeatedly divmod by 10^9 (BASE) to extract digits in base 10^9
    BigInt cur = bigint_copy(a);
    cur.sign = 1;
    // repeatedly divide by BASE and collect remainders
    // implement division by small base (BASE) using schoolbook
    // Because our internal base == BASE, we can directly use digits.
    // So just print limbs.
    // highest limb without leading zeros, then others padded with BASE_DIGS
    size_t n = cur.len;
    // estimate chars
    size_t estimate = n * BASE_DIGS + 5;
    char *buf = malloc(estimate);
    char tmp[64];
    buf[0] = '\0';
    if (a->sign < 0) strcat(buf, "-");
    // print most significant limb
    sprintf(tmp, "%u", cur.d[cur.len - 1]);
    strcat(buf, tmp);
    for (size_t i = cur.len - 1; i-- > 0;) {
        sprintf(tmp, "%0*u", BASE_DIGS, cur.d[i]);
        strcat(buf, tmp);
    }
    bigint_free(&cur);
    return buf;
}

// ---------- Rational type ----------
typedef struct {
    BigInt n; // numerator
    BigInt d; // denominator > 0
} Rational;

Rational rational_make(BigInt num, BigInt den) {
    if (den.len == 0) { fprintf(stderr, "Denominator zero in rational_make\n"); exit(1); }
    // ensure denominator positive sign
    if (den.sign < 0) {
        den.sign = 1;
        num.sign *= -1;
    }
    // reduce by gcd
    BigInt g = bigint_gcd(bigint_copy(num), bigint_copy(den));
    if (!(g.len == 0)) {
        // divide num and den by g (but we don't have bigint division by big-int)
        // However, since g divides both, we can do repeated subtraction? That'd be inefficient.
        // Implement division by small using conversion: we need general bigint division by bigint.
        // To avoid full division, we'll implement a simple division routine for dividing by g using
        // schoolbook long division with base BASE. (Implement now)
        // Implement bigint_divide_by_bigint: returns quotient (assumes divisible)
        // For simplicity we'll implement a general bigint division that returns quotient and remainder.
    }
    // We'll implement reduce using general division below. For now just set - but we must reduce.
    // So call a helper to divide by g for both num and den.
    // We'll implement bigint_divmod (quotient, remainder).
    // (Implementation below)
    // Move on...
    Rational r;
    r.n = num;
    r.d = den;
    return r;
}

// We need general bigint division (q = a / b, r = a % b) with b > 0.
// Implemented using normalized long division (base BASE).
// Returns quotient and remainder (both new BigInts), caller must free.
void bigint_divmod(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (b->len == 0) { fprintf(stderr, "Division by zero in bigint_divmod\n"); exit(1); }
    // handle zero
    if (a->len == 0) {
        *q_out = bigint_zero();
        *r_out = bigint_zero();
        return;
    }
    int sign_q = a->sign * b->sign;
    // work on absolute values
    BigInt ua = bigint_abs(a);
    BigInt ub = bigint_abs(b);
    int cmp = cmp_abs(&ua, &ub);
    if (cmp < 0) {
        *q_out = bigint_zero();
        *r_out = ua; // remainder is a
        r_out->sign = a->sign;
        bigint_free(&ub);
        return;
    }
    if (ub.len == 1) {
        // divide by single-limb ub.d[0] -> fast path
        uint32_t v = ub.d[0];
        BigInt q;
        q.d = calloc(ua.len, sizeof(uint32_t));
        q.len = ua.len;
        q.sign = sign_q;
        uint64_t carry = 0;
        for (size_t i = ua.len; i-- > 0;) {
            uint64_t cur = ua.d[i] + carry * BASE;
            q.d[i] = (uint32_t)(cur / v);
            carry = cur % v;
        }
        trim(&q);
        *q_out = q;
        BigInt rem = bigint_from_uint64(carry);
        rem.sign = a->sign;
        *r_out = rem;
        bigint_free(&ua); bigint_free(&ub);
        return;
    }
    // general long division
    size_t n = ub.len;
    size_t m = ua.len - n;
    // normalize divisor to have highest limb >= BASE/2 by multiplying both by factor
    uint64_t f = (uint64_t)BASE / ((uint64_t)ub.d[n - 1] + 1);
    BigInt un = bigint_mul_small(&ua, (uint32_t)f);
    BigInt vn = bigint_mul_small(&ub, (uint32_t)f);
    // ensure un has one extra limb
    if (un.len == ua.len) {
        un.d = realloc(un.d, sizeof(uint32_t) * (un.len + 1));
        un.d[un.len++] = 0;
    }
    BigInt q;
    q.len = m + 1;
    q.d = calloc(q.len, sizeof(uint32_t));
    q.sign = sign_q;
    for (size_t j = m + 1; j-- > 0;) {
        size_t jn = j + n;
        uint64_t ujn = (uint64_t)un.d[jn];
        uint64_t ujn1 = (jn > 0) ? un.d[jn - 1] : 0;
        uint64_t ujn2 = (jn > 1) ? un.d[jn - 2] : 0;
        __uint128_t numerator = (__uint128_t)ujn * BASE + ujn1;
        uint64_t qhat = (uint64_t)(numerator / vn.d[n - 1]);
        if (qhat >= BASE) qhat = BASE - 1;
        // multiply and subtract
        // temp = vn * qhat
        uint64_t borrow = 0;
        for (size_t i = 0; i < n; ++i) {
            __uint128_t p = (__uint128_t)vn.d[i] * qhat + borrow;
            uint32_t ph = (uint32_t)(p % BASE);
            borrow = (uint64_t)(p / BASE);
            // subtract ph from un[j+i]
            uint64_t sub = (uint64_t)un.d[j + i] - ph;
            if ((int64_t)sub < 0) {
                // borrow
                // borrow from next
                un.d[j + i] = (uint32_t)(sub + BASE);
                borrow += 1;
                // will decrease carry into subtraction step
            } else {
                un.d[j + i] = (uint32_t)sub;
            }
        }
        // subtract borrow from un[j + n]
        uint64_t sub2 = (uint64_t)un.d[j + n] - borrow;
        if ((int64_t)sub2 < 0) {
            // qhat was too big, fix by decrementing qhat and adding vn back
            qhat--;
            uint64_t carry = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t sum = (uint64_t)un.d[j + i] + vn.d[i] + carry;
                un.d[j + i] = (uint32_t)(sum % BASE);
                carry = sum / BASE;
            }
            un.d[j + n] = (uint32_t)((uint64_t)un.d[j + n] + carry);
        } else {
            un.d[j + n] = (uint32_t)sub2;
        }
        q.d[j] = (uint32_t)qhat;
    }
    trim(&q);
    // remainder = un / f
    // construct remainder from un (lowest n limbs)
    BigInt r;
    r.len = n;
    r.d = calloc(n, sizeof(uint32_t));
    for (size_t i = 0; i < n; ++i) r.d[i] = un.d[i];
    trim(&r);
    // divide r by f (small)
    if (f != 1) {
        // divide r by f
        BigInt rq;
        rq.d = calloc(r.len, sizeof(uint32_t));
        rq.len = r.len;
        rq.sign = 1;
        uint64_t carry = 0;
        for (size_t i = r.len; i-- > 0;) {
            uint64_t cur = (uint64_t)carry * BASE + r.d[i];
            rq.d[i] = (uint32_t)(cur / f);
            carry = cur % f;
        }
        trim(&rq);
        bigint_free(&r);
        r = rq;
    }
    r.sign = a->sign;
    q.sign = sign_q;
    bigint_free(&un);
    bigint_free(&vn);
    bigint_free(&ua);
    bigint_free(&ub);
    *q_out = q;
    *r_out = r;
}

// divide assuming exact division (remainder zero) else quotient floor
BigInt bigint_div_exact(const BigInt *a, const BigInt *b) {
    BigInt q, r;
    bigint_divmod(a, b, &q, &r);
    if (!(r.len == 0)) {
        // not exact, still return quotient
    }
    return q;
}

// reduce rational r = n/d by gcd
void rational_reduce(Rational *r) {
    BigInt g = bigint_gcd(bigint_copy(r->n), bigint_copy(r->d));
    if (!(g.len == 0)) {
        BigInt qn = bigint_div_exact(&r->n, &g);
        BigInt qd = bigint_div_exact(&r->d, &g);
        bigint_free(&r->n);
        bigint_free(&r->d);
        r->n = qn;
        r->d = qd;
    }
    bigint_free(&g);
    // ensure denominator positive
    if (r->d.sign < 0) {
        r->d.sign = 1;
        r->n.sign *= -1;
    }
}

// rational constructors
Rational rational_from_bigint(const BigInt *num) {
    Rational r;
    r.n = bigint_copy(num);
    r.d = bigint_from_uint64(1);
    rational_reduce(&r);
    return r;
}
Rational rational_zero() {
    Rational r;
    r.n = bigint_zero();
    r.d = bigint_from_uint64(1);
    return r;
}
Rational rational_one() {
    Rational r;
    r.n = bigint_from_uint64(1);
    r.d = bigint_from_uint64(1);
    return r;
}

// rational add
Rational rational_add(const Rational *a, const Rational *b) {
    // a.n/a.d + b.n/b.d = (a.n*b.d + b.n*a.d) / (a.d*b.d)
    BigInt t1 = bigint_mul(&a->n, &b->d);
    BigInt t2 = bigint_mul(&b->n, &a->d);
    BigInt num = bigint_add(&t1, &t2);
    bigint_free(&t1); bigint_free(&t2);
    BigInt den = bigint_mul(&a->d, &b->d);
    Rational r; r.n = num; r.d = den;
    rational_reduce(&r);
    return r;
}
Rational rational_sub(const Rational *a, const Rational *b) {
    BigInt t1 = bigint_mul(&a->n, &b->d);
    BigInt t2 = bigint_mul(&b->n, &a->d);
    BigInt num = bigint_sub(&t1, &t2);
    bigint_free(&t1); bigint_free(&t2);
    BigInt den = bigint_mul(&a->d, &b->d);
    Rational r; r.n = num; r.d = den;
    rational_reduce(&r);
    return r;
}
Rational rational_mul(const Rational *a, const Rational *b) {
    BigInt num = bigint_mul(&a->n, &b->n);
    BigInt den = bigint_mul(&a->d, &b->d);
    Rational r; r.n = num; r.d = den;
    rational_reduce(&r);
    return r;
}
Rational rational_div(const Rational *a, const Rational *b) {
    if (b->n.len == 0) { fprintf(stderr, "Division by zero rational\n"); exit(1); }
    BigInt num = bigint_mul(&a->n, &b->d);
    BigInt den = bigint_mul(&a->d, &b->n);
    Rational r; r.n = num; r.d = den;
    rational_reduce(&r);
    return r;
}

// print rational
char *rational_to_string(const Rational *r) {
    char *ns = bigint_to_string(&r->n);
    char *ds = bigint_to_string(&r->d);
    if (r->d.len == 0 || (r->d.len == 1 && r->d.d && r->d.d[0] == 1)) {
        // integer
        char *ret = malloc(strlen(ns) + 1);
        strcpy(ret, ns);
        free(ns); free(ds);
        return ret;
    } else {
        size_t len = strlen(ns) + strlen(ds) + 2;
        char *ret = malloc(len + 1);
        sprintf(ret, "%s/%s", ns, ds);
        free(ns); free(ds);
        return ret;
    }
}

// ---------- Gaussian elimination with Rational ----------
// M is k x (k+1) matrix, stored as Rational**
Rational *gaussian_elim(Rational **M, int k) {
    int n = k;
    int cols = k + 1;
    int row = 0;
    for (int col = 0; col < n && row < n; ++col) {
        // find pivot row
        int sel = -1;
        for (int i = row; i < n; ++i) {
            if (!(M[i][col].n.len == 0)) { sel = i; break; }
        }
        if (sel == -1) continue;
        if (sel != row) {
            // swap rows
            Rational *tmp = M[sel];
            M[sel] = M[row];
            M[row] = tmp;
        }
        // normalize pivot row
        Rational pivot = M[row][col];
        // divide entire row by pivot
        for (int j = col; j < cols; ++j) {
            Rational t = rational_div(&M[row][j], &pivot);
            // replace
            // free old
            bigint_free(&M[row][j].n); bigint_free(&M[row][j].d);
            M[row][j] = t;
        }
        // eliminate other rows
        for (int i = 0; i < n; ++i) {
            if (i == row) continue;
            Rational factor = M[i][col];
            if (factor.n.len == 0) continue;
            for (int j = col; j < cols; ++j) {
                Rational prod = rational_mul(&factor, &M[row][j]);
                Rational newval = rational_sub(&M[i][j], &prod);
                // free old
                bigint_free(&M[i][j].n); bigint_free(&M[i][j].d);
                bigint_free(&prod.n); bigint_free(&prod.d);
                M[i][j] = newval;
            }
        }
        row++;
    }
    // extract solution
    Rational *sol = malloc(sizeof(Rational) * n);
    for (int i = 0; i < n; ++i) {
        int lead = -1;
        for (int j = 0; j < n; ++j) {
            if (!(M[i][j].n.len == 0)) { lead = j; break; }
        }
        if (lead == -1) { fprintf(stderr, "Degenerate system or no unique solution\n"); exit(1); }
        sol[lead] = M[i][n]; // take augmented value
    }
    return sol;
}

// ---------- Simple JSON parser (strict) ----------
// We expect JSON as in the examples. This parser will:
// - extract keys.k (integer)
// - find numeric-named entries "1","2",... and for each read base and value strings
// It's not a full JSON parser but works for the problem input format.

char *read_file_to_string(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long len = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc(len + 1);
    if (!buf) { fclose(f); return NULL; }
    if (fread(buf, 1, len, f) != (size_t)len) { free(buf); fclose(f); return NULL; }
    buf[len] = '\0';
    fclose(f);
    return buf;
}

// get integer value of keys.k
int parse_k(const char *json) {
    const char *p = strstr(json, "\"keys\"");
    if (!p) return -1;
    const char *q = strstr(p, "\"k\"");
    if (!q) return -1;
    q = strchr(q, ':');
    if (!q) return -1;
    q++;
    while (*q && isspace((unsigned char)*q)) q++;
    int val = atoi(q);
    return val;
}

// Helper to extract the object node for numeric key like "3"
int extract_entry_base_value(const char *json, const char *key, char *base_out, size_t bsiz, char *value_out, size_t vsiz) {
    // find "\"key\""
    char keypat[64];
    snprintf(keypat, sizeof(keypat), "\"%s\"", key);
    const char *p = strstr(json, keypat);
    if (!p) return 0;
    // find the opening brace for this object
    const char *obj = strstr(p, "{");
    if (!obj) return 0;
    // find "base"
    const char *b = strstr(obj, "\"base\"");
    if (!b) return 0;
    b = strchr(b, ':');
    if (!b) return 0;
    b++;
    while (*b && isspace((unsigned char)*b)) b++;
    // base value could be in quotes
    if (*b == '\"') {
        b++;
        const char *bend = strchr(b, '\"');
        if (!bend) return 0;
        size_t len = bend - b;
        if (len >= bsiz) len = bsiz - 1;
        strncpy(base_out, b, len);
        base_out[len] = '\0';
    } else {
        // numeric bare
        char tmp[64]; int idx=0;
        while (*b && (isdigit((unsigned char)*b) || *b=='-')) { tmp[idx++]=*b; b++; if (idx+1>= (int)sizeof(tmp)) break;}
        tmp[idx]=0;
        strncpy(base_out, tmp, bsiz-1); base_out[bsiz-1]=0;
    }
    // find "value"
    const char *v = strstr(obj, "\"value\"");
    if (!v) return 0;
    v = strchr(v, ':');
    if (!v) return 0;
    v++;
    while (*v && isspace((unsigned char)*v)) v++;
    if (*v == '\"') {
        v++;
        const char *vend = strchr(v, '\"');
        if (!vend) return 0;
        size_t len = vend - v;
        if (len >= vsiz) len = vsiz - 1;
        strncpy(value_out, v, len);
        value_out[len] = '\0';
    } else {
        // bare token
        char tmp[1024]; int idx=0;
        while (*v && !isspace((unsigned char)*v) && *v!=',' && *v!='}') { tmp[idx++]=*v; v++; if (idx+1>= (int)sizeof(tmp)) break; }
        tmp[idx]=0;
        strncpy(value_out, tmp, vsiz-1); value_out[vsiz-1]=0;
    }
    return 1;
}

// collect numeric keys and their objects (we store keys as integers)
typedef struct {
    int key;
    char base[64];
    char value[2048];
} Entry;

int is_digits_string(const char *s) {
    if (!s || !*s) return 0;
    for (; *s; ++s) if (!isdigit((unsigned char)*s)) return 0;
    return 1;
}

int compare_entry(const void *a, const void *b) {
    Entry *A = (Entry*)a; Entry *B = (Entry*)b;
    return (A->key - B->key);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s input.json\n", argv[0]); return 1; }
    char *json = read_file_to_string(argv[1]);
    if (!json) { fprintf(stderr, "Failed to open %s\n", argv[1]); return 1; }

    int k = parse_k(json);
    if (k <= 0) { fprintf(stderr, "Failed to parse keys.k or invalid\n"); free(json); return 1; }

    // scan JSON for "..." tokens that are digits
    // naive approach: scan for "..." tokens and if they are digits, consider them keys
    Entry *entries = malloc(sizeof(Entry) * 256);
    int cnt = 0;
    const char *p = json;
    while ((p = strchr(p, '"')) != NULL) {
        p++; // move past quote
        const char *q = strchr(p, '"');
        if (!q) break;
        size_t len = q - p;
        if (len > 0 && len < 64) {
            char token[64]; strncpy(token, p, len); token[len]=0;
            if (is_digits_string(token)) {
                // skip if token equals "keys"
                if (strcmp(token, "keys") != 0) {
                    // try to extract base and value for this entry
                    char base[64]; char value[2048];
                    if (extract_entry_base_value(json, token, base, sizeof(base), value, sizeof(value))) {
                        entries[cnt].key = atoi(token);
                        strncpy(entries[cnt].base, base, sizeof(entries[cnt].base)-1);
                        entries[cnt].base[sizeof(entries[cnt].base)-1]=0;
                        strncpy(entries[cnt].value, value, sizeof(entries[cnt].value)-1);
                        entries[cnt].value[sizeof(entries[cnt].value)-1]=0;
                        cnt++;
                    }
                }
            }
        }
        p = q + 1;
    }
    if (cnt < k) { fprintf(stderr, "Need at least %d numeric entries, found %d\n", k, cnt); free(entries); free(json); return 1; }
    qsort(entries, cnt, sizeof(Entry), compare_entry);

    // pick first k entries
    Entry *pts = entries; // already sorted
    // Build matrix A (k x k) and Y (k)
    int m = k - 1;
    // allocate matrix M as Rational pointers
    Rational **M = malloc(sizeof(Rational*) * k);
    for (int i = 0; i < k; ++i) {
        M[i] = malloc(sizeof(Rational) * (k + 1));
        // initialize to zero
        for (int j = 0; j <= k; ++j) {
            M[i][j].n = bigint_zero();
            M[i][j].d = bigint_from_uint64(1);
        }
    }
    for (int i = 0; i < k; ++i) {
        int xVal = pts[i].key;
        int base = atoi(pts[i].base);
        if (base < 2 || base > 36) { fprintf(stderr, "Unsupported base %d\n", base); return 1; }
        BigInt yi = bigint_from_base_str(pts[i].value, base);
        // Y[i] = yi
        M[i][k].n = yi;
        bigint_free(&M[i][k].d); M[i][k].d = bigint_from_uint64(1);

        // compute powers of xVal
        BigInt pwr = bigint_from_uint64(1);
        BigInt bx = bigint_from_uint64((uint64_t)xVal);
        for (int jcol = 0; jcol <= m; ++jcol) {
            // M[i][jcol] = pwr (as rational)
            bigint_free(&M[i][jcol].n);
            bigint_free(&M[i][jcol].d);
            M[i][jcol].n = bigint_copy(&pwr);
            M[i][jcol].d = bigint_from_uint64(1);
            // pwr *= xVal
            BigInt np = bigint_mul(&pwr, &bx);
            bigint_free(&pwr);
            pwr = np;
        }
        bigint_free(&pwr);
        bigint_free(&bx);
    }

    // Solve using gaussian_elim
    Rational *sol = gaussian_elim(M, k);

    // print a0 = sol[0]
    char *out = rational_to_string(&sol[0]);
    printf("%s\n", out);
    free(out);

    // cleanup
    for (int i = 0; i < k; ++i) {
        // free entire row
        for (int j = 0; j <= k; ++j) {
            bigint_free(&M[i][j].n);
            bigint_free(&M[i][j].d);
        }
        free(M[i]);
    }
    free(M);
    for (int i = 0; i < k; ++i) {
        bigint_free(&sol[i].n); bigint_free(&sol[i].d);
    }
    free(sol);
    free(entries);
    free(json);
    return 0;
}
