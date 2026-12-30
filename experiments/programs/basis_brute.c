/* Independent enumeration for one rank-eight part of the 12-bit example.
   A class has one vector, a passing multiplicity and a failing multiplicity.
   Enumerate independent subsets directly with insertion-only elimination.
   Eight selected vectors and total weight at most 8192 give a strict
   2^105 bound on each accumulated coefficient. Use 128-bit arithmetic. */
typedef unsigned long long word;
typedef unsigned __int128 wide;
typedef struct {
    unsigned length;
    const unsigned *data;
    const unsigned *shared;
    unsigned basis[12];
    wide total[9][8][9];
} State;

static unsigned reduce(const State *s, unsigned x) {
    for (int i=11; i>=0; --i)
        if ((x>>i)&1) x ^= s->basis[i];
    return x;
}

static void walk(State *s, unsigned start, unsigned n, const wide *weights) {
    if (n>=6) {
        unsigned mask = 0;
        for (unsigned i=0; i<3; ++i)
            if (!reduce(s,s->shared[i])) mask |= 1u<<i;
        for (unsigned i=0; i<=n; ++i)
            s->total[n][mask][i] += weights[i];
    }
    if (n==8) return;
    for (unsigned p=start; p<s->length && n+s->length-p>=6; ++p) {
        const unsigned *entry = s->data+3*p;
        unsigned x = reduce(s,entry[0]);
        if (x==0) continue;
        unsigned j = 0;
        while ((x>>(j+1))!=0) ++j;
        s->basis[j] = x;
        wide next[9] = {0};
        for (unsigned i=0; i<=n; ++i) {
            next[i] += weights[i]*entry[1];
            next[i+1] += weights[i]*entry[2];
        }
        walk(s,p+1,n+1,next);
        s->basis[j] = 0;
    }
}

int enumerate(unsigned length,const unsigned *data,const unsigned *shared,word *out) {
    if (!length || length>40) return 1;
    word pop = 0;
    for (unsigned j=0;j<length;++j) {
        if (data[3*j]>=4096) return 2;
        pop += (word)data[3*j+1]+data[3*j+2];
    }
    if (pop>8192) return 3;
    State s = {.length=length, .data=data, .shared=shared};
    wide unit[1] = {1};
    walk(&s,0,0,unit);
    for (unsigned k=0; k<9; ++k)
        for (unsigned mask=0; mask<8; ++mask)
            for (unsigned i=0; i<9; ++i) {
                wide x = s.total[k][mask][i];
                *out++ = (word)x;
                *out++ = (word)(x>>64);
            }
    return 0;
}
