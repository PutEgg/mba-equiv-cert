/* Two integer counts of ordered pairs of n-bit unsigned inputs for
   which the most significant bit of their 2n-bit product is set.
   All products here fit in 64 bits. The full shift histogram is
   computed separately. Compile this file alone as a shared library. */
typedef unsigned long long word;
_Static_assert(sizeof(word) == 8, "needs a 64-bit unsigned type");

word by_rows(unsigned n) {
    if (n < 1 || n > 32) return 0;
    const word end = 1ULL << n;
    const word last = (1ULL << (2*n - 1)) - 1;
    word total = 0;
    for (word a = end/2 + 1; a < end; a++)
        total += (end - 1) - last / a;
    return total;
}

word by_square(unsigned n) {
    if (n < 1 || n > 32) return 0;
    const word end = 1ULL << n;
    const word goal = 1ULL << (2*n - 1);
    word diagonal = end - 1;
    while (diagonal * diagonal >= goal) --diagonal;
    /* The quadrant above the diagonal threshold is full. The two
       mirror strips have equal area. Walk one without division. */
    const word size = end - diagonal - 1;
    word strip = 0, a = diagonal;
    for (word b = diagonal + 1; b < end; ++b) {
        while (a*b >= goal) --a;
        strip += diagonal - a;
    }
    return size*size + 2*strip;
}
