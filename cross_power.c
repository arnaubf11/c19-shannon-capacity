/* Optional independent sign check. Build with a C compiler and GMP.
   cc -O2 cross_power.c -lgmp -o cross_power
   ./cross_power
   No Lean, Python, root routine or floating-point approximation is used.
*/
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>

static void read_decimal(mpz_t value, const char *name, size_t digits,
                         unsigned long residue) {
    FILE *file = fopen(name, "rb");
    if (!file) { perror(name); exit(EXIT_FAILURE); }
    char *buf = malloc(digits + 1);
    if (!buf || fread(buf, 1, digits, file) != digits || fgetc(file) != '\n'
        || fgetc(file) != EOF || ferror(file)) {
        fprintf(stderr, "Invalid length in %s\n", name);
        exit(EXIT_FAILURE);
    }
    fclose(file);
    for (size_t i = 0; i < digits; ++i) {
        if (buf[i] < '0' || buf[i] > '9' || (!i && buf[i] == '0')) {
            fprintf(stderr, "Invalid digits in %s\n", name);
            exit(EXIT_FAILURE);
        }
    }
    buf[digits] = '\0';
    if (mpz_set_str(value, buf, 10) || mpz_fdiv_ui(value, 1000000007UL) != residue) {
        fprintf(stderr, "Incorrect integer in %s\n", name);
        exit(EXIT_FAILURE);
    }
    free(buf);
}

int main(void) {
    mpz_t m, ma, x, y;
    mpz_inits(m, ma, x, y, NULL);
    read_decimal(m, "m.txt", 13958, 847568781UL);
    read_decimal(ma, "m_A.txt", 14373, 188958459UL);
    /* 14800 / 4 = 3700, 14372 / 4 = 3593. */
    mpz_pow_ui(x, m, 3700);
    mpz_pow_ui(y, ma, 3593);
    int greater = mpz_cmp(x, y) > 0;
    mpz_clears(m, ma, x, y, NULL);
    puts(greater ? "PASS. m^3700 > m_A^3593." : "FAIL. Strict comparison failed.");
    return greater ? EXIT_SUCCESS : EXIT_FAILURE;
}
