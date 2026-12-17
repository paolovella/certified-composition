#!/usr/bin/env python3
"""CPP-01: write LCore/Slice2/CSrcH.lean, the C texts the second front end reads, as lists of character codes.

As `cfront_gen.py` does for `CSrc.lean`: the codes are not trusted for being generated here. CSrcH.lean's `#eval` reads the vendored
files whenever it is compiled, and fails the compile if the original is not their lines. Each variant is one stated replacement in the
original, shown above its codes. The small texts (`SMALL`) are written here in full, and are not libsodium's.

Usage, from l-core/: python3 test/cfront32_gen.py
"""
import hashlib, sys

D = '../third_party/libsodium-1.0.20/'
PINS = [
    ('core_hchacha20.c', '9c891c646f9e6ec20d0597464d5d987512697a3d5b00051ad9ed67501ebdecc9'),
    ('common.h', '3fdf08c849845319595e6e3964c9567d9b315ab4d293054b5b84b0415a0f2e56'),
    ('crypto_core_hchacha20.h', 'd2a265946fab3fddb8ee4b7ee6b3fb34b6526efa6ba45c6609c7e395ed302fc1'),
    ('xchacha20.c', 'a35a93ad9c3691a5be6eb5a1a74b229ab5d8d40c804bae27c01738d295f5a96f'),
]
for f, h in PINS:
    if hashlib.sha256(open(D + f, 'rb').read()).hexdigest() != h:
        sys.exit(f + ' does not match its pinned sha256')
cl = open(D + 'common.h', 'rb').read().decode('ascii').split('\n')
hl = open(D + 'core_hchacha20.c', 'rb').read().decode('ascii').split('\n')

# CPP-01-READING section 0. common.h: 33-38; 100-103, 109-113, 115; 117-120, 124-127, 129. core_hchacha20.c: 8-14; 16-69.
# The groups are separated by one empty line each, which is not a line of either file.
hch = '\n'.join(cl[32:38] + [''] + cl[99:103] + cl[108:113] + cl[114:115] + [''] + cl[116:120] + cl[123:127] + cl[128:129] + [''] +
                hl[7:14] + [''] + hl[15:69]) + '\n'
assert hch.startswith('#define ROTL32(X, B) rotl32((X), (B))\nstatic inline uint32_t\nrotl32(')
assert 'NATIVE_LITTLE_ENDIAN' not in hch and 'memcpy' not in hch and '#if' not in hch and '#e' not in hch
assert hch.count('#define') == 4 and hch.endswith('    return 0;\n}\n')

# A small program of this repository's own, for the rules of the parser and the reader: every form the subset has, once.
mini = """#define GET(P) get16(P)
static inline uint32_t
get16(const unsigned char p[2])
{
    uint32_t w = (uint32_t) p[0];
    w |= (uint32_t) p[1] << 8;
    return w;
}
static inline uint32_t
rot(const uint32_t x, const int b)
{
    return (x << b) | (x >> (32 - b));
}
static inline void
put8(uint8_t q[1], uint32_t w)
{
    q[0] = (uint8_t) w;
}
int
mini(unsigned char *o, const unsigned char *a, const unsigned char *p)
{
    int      i;
    uint32_t x, y;

    if (p == NULL) {
        x = 0x7U;
    } else {
        x = GET(p + 0);
    }
    y = GET(a + 6);
    for (i = 0; i < 3; i++) {
        do { x += y; } while(0);
        x = rot(x ^ y, 8);
    }
    put8(o + 7, x);
    return 0;
}
"""
PUT_OLD = '    q[0] = (uint8_t) w;'
PUT_NEW = '    int i;\n\n    for (i = 0; i < 1; i++) {\n        q[0] = (uint8_t) w;\n    }'
assert mini.count(PUT_OLD) == 1
# `miniHL` is the variant `miniHelperLoop` below, as a base for one more replacement.
# `miniNop` is `miniC` with a helper whose window has no bytes, called once: only the window's own bound can refuse its argument.
NOP_DEF = 'static inline void\nnop(const unsigned char q[0])\n{\n}\nint\nmini('
NOP_CALL = '    nop(a + 7);\n    put8(o + 7, x);'
assert mini.count('int\nmini(') == 1 and mini.count('    put8(o + 7, x);') == 1
miniNop = mini.replace('int\nmini(', NOP_DEF).replace('    put8(o + 7, x);', NOP_CALL)
BASES = {'hchacha': hch, 'mini': mini, 'miniHL': mini.replace(PUT_OLD, PUT_NEW), 'miniNop': miniNop}
WHOSE = {'hchacha': 'libsodium\'s text', 'mini': '`miniC`', 'miniHL': '`miniHelperLoopC`',
         'miniNop': '`miniC` with `static inline void nop(const unsigned char q[0]) { }` added and called as `nop(a + 7);`'}
ROT_BODY = 'return (x << b) | (x >> (32 - b));'
# `miniK` is `miniC` with `rot` rotating by 8 whatever its `int` argument: only the argument's own bound can refuse it.
assert mini.count(ROT_BODY) == 1
BASES['miniK'] = mini.replace(ROT_BODY, 'return (x << 8) | (x >> 24);')
WHOSE['miniK'] = '`miniC` with `rot`\'s body `return (x << 8) | (x >> 24);`, which does not use `b`'
OPS_AT = '    put8(o + 7, x);'
INTO_OLD = '        x = rot(x ^ y, 8);\n    }\n    put8(o + 7, x);'
INTO_NEW = '        x = rot(x ^ y, 8);\n        put8(o + 7, x);\n    }'

# (name, base, why, old, new): one replacement in a base text
VARIANTS = [
    # the acceptance's own, in libsodium's text
    ('hchachaOffset', 'hchacha', 'a helper whose pointer argument is not a fixed offset', 'x4  = LOAD32_LE(k +  0);', 'x4  = LOAD32_LE(k +  i);'),
    # the parser
    ('miniIfZero', 'mini', 'an `if` whose condition is not `p == NULL`', 'if (p == NULL) {', 'if (p == 0) {'),
    ('miniCallInExpr', 'mini', 'a call inside an expression', 'y = GET(a + 6);', 'y = GET(a + 6) ^ x;'),
    ('miniCallInExpr2', 'mini', 'a call inside an expression, on the right', 'y = GET(a + 6);', 'y = x ^ GET(a + 6);'),
    ('miniCastConst', 'mini', 'a cast to a qualified type', 'q[0] = (uint8_t) w;', 'q[0] = (const uint8_t) w;'),
    ('miniTwoFuns', 'mini', 'two functions of one name', 'rot(const uint32_t x, const int b)', 'get16(const uint32_t x, const int b)'),
    ('miniReserved', 'mini', 'a reserved word as a name', 'uint32_t x, y;', 'uint32_t x, y, while;'),
    ('miniLocalConst', 'mini', 'a `const` local', '    uint32_t w = (uint32_t) p[0];', '    const uint32_t w = (uint32_t) p[0];'),
    ('miniWhileOne', 'mini', '`do … while (1)`', 'do { x += y; } while(0);', 'do { x += y; } while(1);'),
    ('miniLoopLe', 'mini', 'a loop whose test is not `<`', 'for (i = 0; i < 3; i++) {', 'for (i = 0; i <= 3; i++) {'),
    # the reader
    ('miniIfLocal', 'mini', 'an `if` on a name that is not a stated pointer', 'if (p == NULL) {', 'if (x == NULL) {'),
    ('miniOffset', 'mini', 'a helper whose pointer argument is not a fixed offset', 'y = GET(a + 6);', 'y = GET(a + i);'),
    ('miniPastEnd', 'mini', 'a window past the end of its array', 'y = GET(a + 6);', 'y = GET(a + 7);'),
    ('miniNullWindow', 'mini', 'a window into a pointer stated `NULL`', 'y = GET(a + 6);', 'y = GET(p + 6);'),
    ('miniIndex', 'mini', 'an index outside its window', 'w |= (uint32_t) p[1] << 8;', 'w |= (uint32_t) p[2] << 8;'),
    ('miniUncast', 'mini', 'a byte shifted without its cast', 'w |= (uint32_t) p[1] << 8;', 'w |= p[1] << 8;'),
    ('miniTwoReads', 'mini', 'two array reads in one expression', '    uint32_t w = (uint32_t) p[0];\n    w |= (uint32_t) p[1] << 8;',
     '    uint32_t w = (uint32_t) p[0] | ((uint32_t) p[1] << 8);'),
    ('miniRot0', 'mini', 'a shift by 32', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 0);'),
    ('miniRot31', 'mini', 'a rotation by 31, which is read', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 31);'),
    ('miniRot32', 'mini', 'a shift by 32, on the left', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 32);'),
    ('miniRotVar', 'mini', 'an `int` argument that is not a constant', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, y);'),
    ('miniUnassigned', 'mini', 'a local read before it is assigned', '    y = GET(a + 6);\n', ''),
    ('miniLoopLocal', 'mini', 'a local assigned and then read inside a loop, which is read',
     '    y = GET(a + 6);\n    for (i = 0; i < 3; i++) {\n', '    for (i = 0; i < 3; i++) {\n        y = GET(a + 6);\n'),
    ('miniLoopAssigned', 'mini', 'a local assigned only inside a loop and read after it',
     '    y = GET(a + 6);\n    for (i = 0; i < 3; i++) {\n        do { x += y; } while(0);\n        x = rot(x ^ y, 8);\n    }\n    put8(o + 7, x);',
     '    for (i = 0; i < 3; i++) {\n        y = GET(a + 6);\n        do { x += y; } while(0);\n        x = rot(x ^ y, 8);\n    }\n    put8(o + 7, y);'),
    ('miniConstArray', 'mini', 'a write into a `const` array', 'put8(o + 7, x);', 'put8(a + 7, x);'),
    ('miniConstParam', 'mini', 'a write through a `const` parameter', 'put8(uint8_t q[1], uint32_t w)', 'put8(const uint8_t q[1], uint32_t w)'),
    ('miniStoreU32', 'mini', 'a `uint32_t` stored without its cast', 'q[0] = (uint8_t) w;', 'q[0] = w;'),
    ('miniCallInHelper', 'mini', 'a call inside a helper', '    q[0] = (uint8_t) w;', '    w = rot(w, 8);\n    q[0] = (uint8_t) w;'),
    ('miniNested', 'mini', 'a loop inside a loop', 'do { x += y; } while(0);', 'for (i = 0; i < 3; i++) { x += y; }'),
    ('miniDeclInBlock', 'mini', 'a declaration inside a block', 'do { x += y; } while(0);', 'do { uint32_t z; x += y; } while(0);'),
    ('miniDeclTwice', 'mini', 'a name declared twice', 'uint32_t x, y;', 'uint32_t x, y, x;'),
    ('miniReturn1', 'mini', 'an entry that does not end `return 0;`', '    return 0;', '    return 1;'),
    ('miniLoopFrom1', 'mini', 'a loop that does not start at 0', 'for (i = 0; i < 3; i++) {', 'for (i = 1; i < 3; i++) {'),
    ('miniLoopIndex', 'mini', 'a loop index that is not an `int` local', 'for (i = 0; i < 3; i++) {', 'for (x = 0; x < 3; x++) {'),
    ('miniLoopTwoNames', 'mini', 'a loop whose test names another variable', 'for (i = 0; i < 3; i++) {', 'for (i = 0; x < 3; i++) {'),
    ('miniIndexWritten', 'mini', 'the loop index assigned', 'do { x += y; } while(0);', 'do { x += y; i = 0; } while(0);'),
    ('miniAddConst', 'mini', 'a `uint32_t` added to a literal', 'do { x += y; } while(0);', 'do { x += 1; } while(0);'),
    ('miniBig', 'mini', 'a literal of `2^32`', 'x = 0x7U;', 'x = 0x100000000;'),
    ('miniMax', 'mini', 'the literal `2^32 - 1`, which is read', 'x = 0x7U;', 'x = 0xffffffff;'),
    ('miniVoidValue', 'mini', 'a `void` helper used for its value', 'put8(o + 7, x);', 'x = put8(o + 7, x);'),
    ('miniValueDropped', 'mini', 'a `uint32_t` helper called as a statement', 'x = rot(x ^ y, 8);', 'rot(x ^ y, 8);'),
    ('miniNoReturn', 'mini', 'a `uint32_t` helper that does not end with `return`', '    return (x << b) | (x >> (32 - b));\n',
     '    uint32_t r = (x << b) | (x >> (32 - b));\n'),
    ('miniUnknown', 'mini', 'a call of a function the text does not define', 'x = rot(x ^ y, 8);', 'x = rol(x ^ y, 8);'),
    ('miniArgCount', 'mini', 'a call with too few arguments', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y);'),
    ('miniHelperLoop', 'mini', 'a helper that holds a loop, called outside any loop, which is read', PUT_OLD, PUT_NEW),
    ('miniPutInLoop', 'mini', 'a helper with no loop called inside a loop, which is read', INTO_OLD, INTO_NEW),
    ('miniHelperLoopInLoop', 'miniHL', 'a helper that holds a loop, called inside a loop', INTO_OLD, INTO_NEW),
    ('miniLoopMax', 'mini', 'a loop bound of `2^31 - 1`, which is read', 'for (i = 0; i < 3; i++) {', 'for (i = 0; i < 2147483647; i++) {'),
    ('miniLoopBig', 'mini', 'a loop bound of `2^31`', 'for (i = 0; i < 3; i++) {', 'for (i = 0; i < 2147483648; i++) {'),
    # 2026-11-18: one text per rule that the texts above refuse only together with another (CPP-01 step 5's survivors)
    ('miniOps', 'mini', 'operators of four levels with no parentheses',
     OPS_AT, '    x = x | y ^ x & y;\n    x = y + x << 1;\n' + OPS_AT),
    ('miniOpsParen', 'mini', 'the same with C\'s grouping written out',
     OPS_AT, '    x = x | (y ^ (x & y));\n    x = (y + x) << 1;\n' + OPS_AT),
    ('miniShrSub', 'mini', '`-` inside `>>` with no parentheses', ROT_BODY, 'return (x << b) | (x >> 32 - b);'),
    ('miniSubChain', 'mini', 'two subtractions in a chain', ROT_BODY, 'return (x << b) | (x >> (40 - b - 8));'),
    ('miniIfNil', 'mini', 'an `if` comparing with a name that is not `NULL`', 'if (p == NULL) {', 'if (p == NIL) {'),
    ('miniElsx', 'mini', 'an `if` whose second branch is not `else`', '} else {', '} elsx {'),
    ('miniWhale', 'mini', 'a `do` closed by a word that is not `while`', '} while(0);', '} whale(0);'),
    ('miniDupParam', 'mini', 'two parameters of one name', 'rot(const uint32_t x, const int b)', 'rot(const uint32_t x, const int x)'),
    ('miniExtern', 'mini', 'a helper that is not `static`', 'static inline uint32_t\nrot', 'extern inline uint32_t\nrot'),
    ('miniLong', 'mini', 'an entry that does not return `int`', 'int\nmini(', 'long\nmini('),
    ('miniSubNeg', 'mini', 'a constant subtraction below zero', ROT_BODY, 'return (x << b) | (x >> (b - 9));'),
    ('miniSubZero', 'mini', 'a constant subtraction to zero, which is read', ROT_BODY, 'return (x << b) | (x >> (b - 8));'),
    ('miniByteNoCast', 'mini', 'a byte assigned to a `uint32_t` without its cast', 'uint32_t w = (uint32_t) p[0];', 'uint32_t w = p[0];'),
    ('miniNop8', 'miniNop', 'a window argument at the end of its array, which is read', 'nop(a + 7);', 'nop(a + 8);'),
    ('miniNop9', 'miniNop', 'a window argument past the end of its array', 'nop(a + 7);', 'nop(a + 9);'),
    ('miniGetWritable', 'mini', 'a `const` array passed to a parameter that is not `const`',
     'get16(const unsigned char p[2])', 'get16(unsigned char p[2])'),
    ('miniIntMax', 'miniK', 'an `int` argument of `2^31 - 1`, which is read', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 2147483647);'),
    ('miniIntBig', 'miniK', 'an `int` argument of `2^31`', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 2147483648);'),
    ('miniExtraArg', 'mini', 'a call with more arguments than parameters', 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 8, 9);'),
    ('miniStorePast', 'mini', 'a store past its window', 'q[0] = (uint8_t) w;', 'q[1] = (uint8_t) w;'),
    ('miniCallInGet', 'mini', 'a call inside a `uint32_t` helper', '    return w;\n}', '    w = rot(w, 8);\n    return w;\n}'),
    ('miniLoopUpdate', 'mini', 'a loop whose update names another variable', 'for (i = 0; i < 3; i++) {', 'for (i = 0; i < 3; x++) {'),
]

T8 = '#define T(X) X X X X X X X X\n'
D1 = '#define D(X) 1\n'
KS = ('#define K1(X) 1\n#define K2(X) K1(K1(X) K1(X))\n#define K3(X) K2(K2(X) K2(X))\n#define K4(X) K3(K3(X) K3(X))\n'
      '#define K5(X) K4(K4(X) K4(X))\n#define K6(X) K5(K5(X) K5(X))\n')
A2 = '#define A(X, Y) X + Y\n'
# (name, what, text): small texts of this repository's own, for the rules of the macro pass
SMALL = [
    ('mSelf', 'a macro that names itself', '#define R(X) (R(X) + 1)\nR(2)\n'),
    ('mSelfOk', 'its neighbour, naming something that is not a macro', '#define R(X) (S(X) + 1)\nR(2)\n'),
    ('mMutual', 'two macros that name each other', '#define A(X) B(X)\n#define B(X) A(X)\nA(1)\n'),
    ('mMutualOk', 'its neighbour, where the second ends the chain', '#define A(X) B(X)\n#define B(X) (X)\nA(1)\n'),
    ('mNestOk', 'a macro in its own argument, which C expands and so does this pass', '#define F(X) (X)\nF(F(1))\n'),
    ('capChain3', 'three levels of a macro that repeats its argument eight times: 512 tokens', T8 + 'T(T(T(x)))\n'),
    ('capChain4', 'four levels: 4096 tokens', T8 + 'T(T(T(T(x))))\n'),
    ('capOut4', 'an output of exactly 2048 tokens', T8 + 'T(T(T(x))) ' * 4 + '\n'),
    ('capOut5', 'an output of 2560 tokens, of which no expansion has more than 512', T8 + 'T(T(T(x))) ' * 5 + '\n'),
    ('capArg4', 'an argument of exactly 2048 tokens, dropped by its macro', T8 + D1 + 'D(' + 'T(T(T(x))) ' * 4 + ')\n'),
    ('capArg5', 'an argument of 2560 tokens, dropped by its macro', T8 + D1 + 'D(' + 'T(T(T(x))) ' * 5 + ')\n'),
    ('capBodyOk', 'a body of 259 tokens after substitution', T8 + D1 + '#define W(X) D(X X X X)\nW(T(T(x)))\n'),
    ('capBody', 'a body of 2051 tokens after substitution, whose expansion is one token', T8 + D1 + '#define W(X) D(X X X X)\nW(T(T(T(x))))\n'),
    ('bud5', 'a chain whose innermost macro drops its argument, five levels: 121 calls and one token', KS + 'K5(x)\n'),
    ('bud6', 'six levels: 364 calls', KS + 'K6(x)\n'),
    ('bud256', 'exactly 256 calls', KS + 'K5(x) K5(x) K3(x) K1(x)\n'),
    ('bud257', '257 calls', KS + 'K5(x) K5(x) K3(x) K1(x) K1(x)\n'),
    ('args2', 'two arguments for two parameters', A2 + 'A(1, 2)\n'),
    ('argsParen', 'a comma inside parentheses does not split', A2 + 'A((1, 2), 3)\n'),
    ('args1', 'one argument for two parameters', A2 + 'A(1)\n'),
    ('argsEmpty', 'an empty argument', A2 + 'A(1, )\n'),
    ('argsOpen', 'a call that does not close', A2 + 'A(1, 2\n'),
    ('dSpaced', 'blanks around `#`, and before a call\'s `(`', '  #  define F(X) X\nF (2)\n'),
    ('dIfdef', 'an `#ifdef`', '#ifdef NATIVE_LITTLE_ENDIAN\nx\n#endif\n'),
    ('dInclude', 'an `#include`', '#include <stdint.h>\nx\n'),
    ('dObject', 'an object-like `#define`', '#define N 4\nN\n'),
    ('dNoParams', 'a `#define` with no parameter', '#define F() 1\nF()\n'),
    ('dSpaceParen', 'a blank before the `(` of a definition, which C reads as object-like', '#define F (X) X\nF (2)\n'),
    ('dDupParam', 'two parameters of one name', '#define F(X, X) X\nF(1, 2)\n'),
    ('dRedefined', 'a macro defined twice', '#define F(X) X\n#define F(X) X\nF(2)\n'),
    ('dHashBody', '`#` in a body', '#define F(X) #X\nF(2)\n'),
    ('dPaste', '`##` in a body', '#define F(X, Y) X ## Y\nF(1, 2)\n'),
    ('dHashText', '`#` in the text', 'x = 1 # 2\n'),
    ('useBare', 'a macro\'s name with no `(` after it', '#define F(X) X\nF + 1\n'),
    ('useBefore', 'a macro used before its definition', 'F(2)\n#define F(X) X\n'),
    ('useOrder', 'a name used before another macro\'s definition, and that macro after it', 'G(2)\n#define F(X) X\nF(3)\n'),
    ('lJoin', 'a backslash before a newline', 'a \\\nb\n'),
    ('lBackslash', 'a backslash before anything else', 'a \\ b\n'),
    ('lPlus', 'a sum', 'a + b\n'),
    ('lSlash', 'a division', 'a / b\n'),
    ('lComment', 'a comment', 'a /* c */ b\n'),
    ('lNums', 'the literals this lexer reads', '0 10 0x10 0x10U 0XfF 7u\n'),
    ('lOctal', 'a decimal literal with a leading zero, which C reads as octal', '010\n'),
    ('lHexEmpty', '`0x` with no digit', '0x\n'),
    ('lNumId', 'a letter directly after a literal', '10a\n'),
    ('lHexId', 'a letter that is not a hex digit directly after one', '0x1g\n'),
    # 2026-11-18: definitions that are never used, so that only the definition's own check can refuse them
    ('dUnusedOk', 'a definition that is never used, which is read', '#define F(X) X\nx\n'),
    ('dUndef', 'a directive that is not `define`, with a definition\'s shape', '#undef F(X) X\nx\n'),
    ('dNoBlank', '`define` followed by something that is not a blank', '#define(F(X) X\nx\n'),
    ('dEmptyUnused', 'a `#define` with no parameter, never used', '#define F() 1\nx\n'),
    ('dDupUnused', 'two parameters of one name, never used', '#define F(X, X) X\nx\n'),
    ('dHashUnused', '`#` in a body, never used', '#define F(X) #X\nx\n'),
    ('capBodyEq', 'a body of exactly 2048 tokens after substitution, which is read',
     '#define D(X) 1\n#define W(X) D(X X X X X)\nW(' + 'x ' * 409 + ')\n'),
]
assert len({n for n, *_ in VARIANTS} | {n for n, *_ in SMALL}) == len(VARIANTS) + len(SMALL)


def codes(s):
    assert all(ord(c) < 128 for c in s)
    out, row = [], []
    for c in s:
        row.append(str(ord(c)))
        if len(row) == 30:
            out.append(', '.join(row))
            row = []
    if row:
        out.append(', '.join(row))
    return '[\n  ' + ',\n  '.join(out) + ']'


parts = ['''/-
  CPP-01: the C texts the second front end reads, as character codes. Generated by `test/cfront32_gen.py`; do not edit.

  The originals are pinned. The `#eval` below runs whenever this file is compiled, and fails the compile unless:
  - the vendored `core_hchacha20.c`, `common.h`, `crypto_core_hchacha20.h` and `xchacha20.c` hash, by `Sha256`, to the release's sha256
    (`PINS`);
  - `hchachaC` is exactly lines 33-38, 100-103, 109-113, 115, 117-120, 124-127 and 129 of `common.h`, then lines 8-14 and 16-69 of
    `core_hchacha20.c`, with one empty line between the groups (`CPP-01-READING` section 0);
  - the header defines the four lengths as read.
  As for `CSrc.lean`: the pins are in an ordinary file, and Lake does not track the vendored files, so an edit to one alone is caught only
  when this file is recompiled (`TP-01`).
-/
import LCore.Slice2.Sha256

namespace LCore.Slice2.CSrcH
''']
parts.append('/-- `rotl32`, `load32_le`, `store32_le` (their portable bodies), `QUARTERROUND` and `crypto_core_hchacha20`, from libsodium '
             f'1.0.20-RELEASE `private/common.h` and `core_hchacha20.c`:\n\n```c\n{hch}```\n-/\ndef hchachaC : List Nat := {codes(hch)}\n')
parts.append(f'/-- **Not libsodium\'s.** A small program with each form the subset has, once:\n\n```c\n{mini}```\n-/\ndef miniC : List Nat := {codes(mini)}\n')
for name, base, why, old, new in VARIANTS:
    assert BASES[base].count(old) == 1, name
    whose = WHOSE[base]
    show = lambda t: '`' + ' '.join(t.split()) + '`' if t.strip() else 'nothing'
    parts.append(f'/-- **Variant** of {whose}, {why}: {show(old)} becomes {show(new)}. -/\n'
                 f'def {name}C : List Nat := {codes(BASES[base].replace(old, new))}\n')
for name, what, text in SMALL:
    parts.append(f'/-- **Not libsodium\'s.** {what}:\n\n```c\n{text}```\n-/\ndef {name}C : List Nat := {codes(text)}\n')
parts.append('/-- The release\'s sha256 for each vendored file, as `CPP-01-READING` records them. -/\ndef PINS : List (String × String) := [\n' +
             ',\n'.join(f'  ("{f}", "{h}")' for f, h in PINS) + ']\n')
parts.append('''/-! **The pin**, checked whenever this file is compiled: an error here fails it. -/
#eval show IO Unit from do
  unless Sha256.selfTest do throw (IO.userError "Sha256 fails its self-test")
  for (f, h) in PINS do
    let b ← IO.FS.readBinFile ("../third_party/libsodium-1.0.20/" ++ f)
    unless Sha256.sha256 b.toList == h do throw (IO.userError s!"{f} does not hash to its pinned sha256")
  let c ← IO.FS.readFile "../third_party/libsodium-1.0.20/common.h"
  let cl := c.splitOn "\\n"
  let h ← IO.FS.readFile "../third_party/libsodium-1.0.20/core_hchacha20.c"
  let hl := h.splitOn "\\n"
  let ln (l : List String) (a b : Nat) : List String := (l.drop (a - 1)).take (b + 1 - a)
  let text := String.intercalate "\\n" (ln cl 33 38 ++ [""] ++ ln cl 100 103 ++ ln cl 109 113 ++ ln cl 115 115 ++ [""] ++
    ln cl 117 120 ++ ln cl 124 127 ++ ln cl 129 129 ++ [""] ++ ln hl 8 14 ++ [""] ++ ln hl 16 69) ++ "\\n"
  unless text.toList.map Char.toNat == hchachaC do
    throw (IO.userError "hchachaC is not its lines of the vendored common.h and core_hchacha20.c")
  let hh ← IO.FS.readFile "../third_party/libsodium-1.0.20/crypto_core_hchacha20.h"
  for d in ["#define crypto_core_hchacha20_OUTPUTBYTES 32U", "#define crypto_core_hchacha20_INPUTBYTES 16U",
            "#define crypto_core_hchacha20_KEYBYTES 32U", "#define crypto_core_hchacha20_CONSTBYTES 16U"] do
    unless (hh.splitOn "\\n").contains d do throw (IO.userError s!"the header has no line {d}")

end LCore.Slice2.CSrcH
''')
open('LCore/Slice2/CSrcH.lean', 'w').write('\n'.join(parts))
print('wrote LCore/Slice2/CSrcH.lean:', len(hch), 'characters in hchachaC')
