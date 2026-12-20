#!/usr/bin/env python3
"""CPP-01 step 3: the second front end's reading of libsodium's `crypto_core_hchacha20`, tested.

The reading is research/2026-11/CPP-01-READING.md. HChaChaPred.lean reads the texts of `CSrcH.lean` with `C32.read` and runs the
programs it gets by L's source semantics. Nothing here runs an image: the image, QEMU and the budget are RC-03's.

  tokens   the macro pass's tokens for the excerpt equal `clang -E`'s on the same text, one for one, and so do `mini`'s. Each function
           of the excerpt is one run of tokens in `clang -E` of the pinned file itself, compiled as libsodium compiles it without
           NATIVE_LITTLE_ENDIAN;
  vectors  the ten HChaCha20 vectors of the release's test/default/xchacha20.c (lines 21 to 30), which that test runs with `c = NULL`:
           L gives each output, and so does clang on the pinned file;
  clang    on random inputs L's output equals clang's on the pinned file, at -O0 and -O2, with and without -DNATIVE_LITTLE_ENDIAN,
           under both statements of `c`; with `c` the bytes of "expand 32-byte k" the second reading gives the vectors too;
  mini     the repository's small program equals clang under both statements of `p`.

Vacuity, so that agreement means something:
  - with -DNATIVE_LITTLE_ENDIAN the excerpt's `load32_le` and `store32_le` are not runs of the preprocessed file: the flag does reach
    the text, and the two builds are different code;
  - the pinned file with one rotation changed (7 to 6) fails every vector and differs from L on every random input;
  - the excerpt with the same change gives other tokens than the pass's;
  - `mini` with its rotation changed (8 to 9) differs from L on some input under each statement.

The stub `export.h` and the two `main`s are this script's. clang runs natively: this says nothing about riscv64 code or about time.

Usage, from l-core/ after `lake build`: python3 test/hchacha_diff.py <scratch directory>
"""
import hashlib
import os
import random
import re
import shutil
import subprocess
import sys

D = '../third_party/libsodium-1.0.20/'
PINS = {
    'core_hchacha20.c': '9c891c646f9e6ec20d0597464d5d987512697a3d5b00051ad9ed67501ebdecc9',
    'common.h': '3fdf08c849845319595e6e3964c9567d9b315ab4d293054b5b84b0415a0f2e56',
    'crypto_core_hchacha20.h': 'd2a265946fab3fddb8ee4b7ee6b3fb34b6526efa6ba45c6609c7e395ed302fc1',
    'xchacha20.c': 'a35a93ad9c3691a5be6eb5a1a74b229ab5d8d40c804bae27c01738d295f5a96f',
}
SIGMA = b'expand 32-byte k'
# libsodium's configure defines CONFIGURED=1; without it private/common.h emits three #warnings, which -Werror makes errors.
LIBSODIUM = ['-DCONFIGURED=1']
ROT_OLD, ROT_NEW = 'C += D; B = ROTL32(B ^ C,  7);', 'C += D; B = ROTL32(B ^ C,  6);'
MINI_OLD, MINI_NEW = 'x = rot(x ^ y, 8);', 'x = rot(x ^ y, 9);'

HCH_MAIN = r"""
#include <stdio.h>
#include <string.h>
#include "crypto_core_hchacha20.h"
static void unhex(const char *s, unsigned char *o, size_t n) {
    size_t i; unsigned v;
    for (i = 0; i < n; i++) { sscanf(s + 2 * i, "%2x", &v); o[i] = (unsigned char) v; }
}
int main(void) {
    char ks[80], is[80], cs[80];
    while (scanf("%79s %79s %79s", ks, is, cs) == 3) {
        unsigned char out[32], in[16], k[32], c[16];
        size_t i;
        if (strlen(ks) != 64 || strlen(is) != 32) return 2;
        memset(out, 0xa5, sizeof out);
        unhex(ks, k, 32); unhex(is, in, 16);
        if (!strcmp(cs, "-")) {
            if (crypto_core_hchacha20(out, in, k, NULL) != 0) return 3;
        } else {
            if (strlen(cs) != 32) return 2;
            unhex(cs, c, 16);
            if (crypto_core_hchacha20(out, in, k, c) != 0) return 3;
        }
        for (i = 0; i < 32; i++) printf("%02x", out[i]);
        printf("\n");
    }
    return 0;
}
"""

MINI_HEAD = "#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <string.h>\n"
MINI_MAIN = r"""
static void unhex(const char *s, unsigned char *o, size_t n) {
    size_t i; unsigned v;
    for (i = 0; i < n; i++) { sscanf(s + 2 * i, "%2x", &v); o[i] = (unsigned char) v; }
}
int main(void) {
    char os[40], as[40], ps[40];
    while (scanf("%39s %39s %39s", os, as, ps) == 3) {
        unsigned char o[8], a[8], p[8];
        size_t i;
        if (strlen(os) != 16 || strlen(as) != 16) return 2;
        unhex(os, o, 8); unhex(as, a, 8);
        if (!strcmp(ps, "-")) {
            if (mini(o, a, NULL) != 0) return 3;
        } else {
            if (strlen(ps) != 16) return 2;
            unhex(ps, p, 8);
            if (mini(o, a, p) != 0) return 3;
        }
        for (i = 0; i < 8; i++) printf("%02x", o[i]);
        printf("\n");
    }
    return 0;
}
"""

TOKEN = re.compile(r'[A-Za-z_]\w*|0[xX][0-9a-fA-F]+[uU]?|[0-9]+[uU]?|>>=|<<=|==|\|=|\+\+|\+=|>>|<<|\S')


def ctoks(text):
    """C text, already preprocessed, as the pass's tokens are printed: a number as N and its value, with a U suffix dropped."""
    out = []
    for t in TOKEN.findall(text):
        if t[0].isdigit():
            t = t.rstrip('uU')
            v = int(t, 16) if t[:2].lower() == '0x' else int(t, 8) if t[0] == '0' and len(t) > 1 else int(t)
            out.append(f'N{v}')
        else:
            out.append(t)
    return out


def null_back(ts):
    """clang -E of the pinned file expands `NULL` to `((void*)0)`, stddef.h's definition; the pass reads `NULL` as a name, which the
    reader then checks. Each run of exactly those seven tokens is put back as `NULL`, and nothing else is changed."""
    pat = ['(', '(', 'void', '*', ')', 'N0', ')']
    out, i = [], 0
    while i < len(ts):
        if ts[i:i + 7] == pat:
            out.append('NULL')
            i += 7
        else:
            out.append(ts[i])
            i += 1
    return out


def functions(ts):
    """Split a token list after each closing brace at depth 0."""
    out, cur, depth = [], [], 0
    for t in ts:
        cur.append(t)
        depth += (t == '{') - (t == '}')
        if t == '}' and depth == 0:
            out.append(cur)
            cur = []
    assert not cur and depth == 0
    return out


def within(needle, hay):
    return '\n' + '\n'.join(needle) + '\n' in '\n' + '\n'.join(hay) + '\n'


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, **kw)
    if r.returncode != 0:
        sys.exit(f"failed ({r.returncode}): {' '.join(cmd)}\n{r.stdout[-1500:]}\n{r.stderr[-1500:]}")
    return r.stdout


def words(inputs, arrays):
    """The input words of a program, from its arrays' bytes: `out#2` is bytes 16 to 23 of `out`, least significant first."""
    ws = []
    for name in inputs:
        base, j = name.split('#')
        ws.append(int.from_bytes(arrays[base][8 * int(j):8 * int(j) + 8], 'little'))
    return ws


def main():
    d = os.path.abspath(sys.argv[1])
    os.makedirs(d, exist_ok=True)
    for f, h in PINS.items():
        if hashlib.sha256(open(D + f, 'rb').read()).hexdigest() != h:
            sys.exit(f + ' does not match its pinned sha256')
    vec_lines = open(D + 'xchacha20.c').read().split('\n')[20:30]
    vectors = [re.search(r'\{ "([0-9a-f]{64})", "([0-9a-f]{32})", "([0-9a-f]{64})" \}', l).groups() for l in vec_lines]
    vectors = [tuple(bytes.fromhex(x) for x in v) for v in vectors]
    assert len(vectors) == 10

    r = random.Random(20261111)
    rb = lambda n: bytes(r.randrange(256) for _ in range(n))
    # (program, arrays): `out` and `o` start with bytes of their own, which a correct run overwrites or keeps as C does.
    cases = [('hch', {'out': rb(32), 'in': i, 'k': k}) for k, i, _ in vectors]
    cases += [('hch', {'out': rb(32), 'in': bytes([x]) * 16, 'k': bytes([x]) * 32}) for x in (0, 255)]
    cases += [('hch', {'out': rb(32), 'in': rb(16), 'k': rb(32)}) for _ in range(200)]
    n_hch = len(cases)
    cases += [('hchc', {'out': rb(32), 'in': i, 'k': k, 'c': SIGMA}) for k, i, _ in vectors]
    cases += [('hchc', {'out': rb(32), 'in': rb(16), 'k': rb(32), 'c': rb(16)}) for _ in range(100)]
    n_hchc = len(cases) - n_hch
    cases += [('minin', {'o': rb(8), 'a': rb(8)}) for _ in range(100)]
    cases += [('minip', {'o': rb(8), 'a': rb(8), 'p': rb(8)}) for _ in range(100)]

    # L's side. The first run only writes progs.txt, which gives each program's inputs in order.
    # Interpreted, one HChaCha20 run takes about a minute; compiled, under two seconds. So the predictor is compiled against the
    # library's static archive, which `lake build LCore:static` makes from the same sources as the oleans.
    sh(['lake', 'build', 'LCore:static'])
    prefix = sh(['lean', '--print-prefix']).strip()
    sh(['lake', 'env', 'lean', '-c', f'{d}/pred.c', 'test/HChaChaPred.lean'])
    sh([f'{prefix}/bin/leanc', '-O2', '-c', '-o', f'{d}/pred.o', f'{d}/pred.c'])
    sh([f'{prefix}/bin/leanc', '-o', f'{d}/pred', f'{d}/pred.o', '.lake/build/lib/libLCore_LCore.a'])
    pred_cmd = [f'{d}/pred', d]
    sh(pred_cmd, input='')
    progs = {}
    for l in open(f'{d}/progs.txt').read().splitlines():
        n, verdict, *inputs = l.split()
        progs[n] = inputs if verdict == 'read' else None
    all_read = len(progs) == 4 and all(v is not None for v in progs.values())
    if not all_read:
        sys.exit(f'FAIL a program was refused by the reader: {progs}')
    sh(pred_cmd, input=''.join(f"{n} {' '.join(map(str, words(progs[n], a)))}\n" for n, a in cases))
    pred = open(f'{d}/pred.txt').read().splitlines()
    assert len(pred) == len(cases), (len(pred), len(cases))
    L, costs, shape_bad = [], {}, 0
    for (n, _), line in zip(cases, pred):
        name, evs, tail = [x.strip() for x in line.split('|')]
        evs = [e.strip() for e in evs.split(';')]
        sink = 'out'  # every `emitB` is on the channel `out` (Slots.runS), whatever the C array is called
        ok = name == n and len(evs) == 2 and evs[0].startswith(f'emit {sink} ') and evs[1] == 'ext ret 0' and tail.startswith('done ')
        shape_bad += not ok
        L.append(bytes(int(x) for x in evs[0].split()[2:]) if ok else b'')
        costs.setdefault(n, set()).add(tail.split()[-1])

    # clang's side: the pinned files, laid out as the release lays them out, with a stub for export.h.
    def tree(name, c_text):
        s = f'{d}/{name}'
        shutil.rmtree(s, ignore_errors=True)
        os.makedirs(f'{s}/private')
        open(f'{s}/core_hchacha20.c', 'w').write(c_text)
        shutil.copy(D + 'crypto_core_hchacha20.h', f'{s}/crypto_core_hchacha20.h')
        shutil.copy(D + 'common.h', f'{s}/private/common.h')
        open(f'{s}/export.h', 'w').write('#define SODIUM_EXPORT\n')
        open(f'{s}/main.c', 'w').write(HCH_MAIN)
        return s

    orig = open(D + 'core_hchacha20.c').read()
    assert orig.count(ROT_OLD) == 1
    src, src_mut = tree('src', orig), tree('src_mut', orig.replace(ROT_OLD, ROT_NEW))
    hex_or = lambda a, k: a[k].hex() if k in a else '-'
    hch_in = ''.join(f"{a['k'].hex()} {a['in'].hex()} {hex_or(a, 'c')}\n" for n, a in cases if n.startswith('hch'))

    def build_run(s, files, flags, inp, n):
        exe = f'{s}/exe' + ''.join(flags).replace('-', '_')
        sh(['clang', '-Wall', '-Werror', *LIBSODIUM, *flags, '-I', s, *[f'{s}/{f}' for f in files], '-o', exe])
        out = sh([exe], input=inp).split()
        assert len(out) == n, (exe, len(out), n)
        return [bytes.fromhex(x) for x in out]

    builds = {}
    for opt in ('-O0', '-O2'):
        for le in ((), ('-DNATIVE_LITTLE_ENDIAN',)):
            builds[' '.join((opt,) + le)] = build_run(src, ['main.c', 'core_hchacha20.c'], [opt, *le], hch_in, n_hch + n_hchc)
    mut = build_run(src_mut, ['main.c', 'core_hchacha20.c'], ['-O2'], hch_in, n_hch + n_hchc)

    mini_text = open(f'{d}/mini.c').read()
    assert mini_text.count(MINI_OLD) == 1
    mini_cases = [(n, a) for n, a in cases if n.startswith('mini')]
    mini_in = ''.join(f"{a['o'].hex()} {a['a'].hex()} {hex_or(a, 'p')}\n" for _, a in mini_cases)
    os.makedirs(f'{d}/mini', exist_ok=True)
    open(f'{d}/mini/mini_main.c', 'w').write(MINI_HEAD + mini_text + MINI_MAIN)
    open(f'{d}/mini/mini_mut.c', 'w').write(MINI_HEAD + mini_text.replace(MINI_OLD, MINI_NEW) + MINI_MAIN)
    mini_builds = {opt: build_run(f'{d}/mini', ['mini_main.c'], [opt], mini_in, len(mini_cases)) for opt in ('-O0', '-O2')}
    mini_mut = build_run(f'{d}/mini', ['mini_mut.c'], ['-O2'], mini_in, len(mini_cases))

    # Tokens.
    def pass_toks(f):
        ls = open(f).read().splitlines()
        assert ls[0].startswith('CALLS '), ls[0]
        return int(ls[0].split()[1]), ls[1:]
    calls, t_hch = pass_toks(f'{d}/toks_hch.txt')
    _, t_mini = pass_toks(f'{d}/toks_mini.txt')
    hch_text = open(f'{d}/hch.c').read()
    assert hch_text.count(ROT_OLD.replace('C += D; ', '')) == 1
    open(f'{d}/hch_mut.c', 'w').write(hch_text.replace(ROT_OLD.replace('C += D; ', ''), ROT_NEW.replace('C += D; ', '')))
    e_hch = ctoks(sh(['clang', '-E', '-P', f'{d}/hch.c']))
    e_hch_mut = ctoks(sh(['clang', '-E', '-P', f'{d}/hch_mut.c']))
    e_mini = ctoks(sh(['clang', '-E', '-P', f'{d}/mini.c']))
    e_orig = null_back(ctoks(sh(['clang', '-E', '-P', *LIBSODIUM, '-I', src, f'{src}/core_hchacha20.c'])))
    e_orig_le = null_back(ctoks(sh(['clang', '-E', '-P', *LIBSODIUM, '-DNATIVE_LITTLE_ENDIAN', '-I', src, f'{src}/core_hchacha20.c'])))
    fns = functions(t_hch)
    names = [f[f.index('(') - 1] for f in fns]
    runs = [within(f, e_orig) for f in fns]
    runs_le = [within(f, e_orig_le) for f in fns]

    fails = 0

    def line(ok, text):
        nonlocal fails
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {text}")

    line(all_read and not shape_bad, f'the reader accepts the four programs, and each of {len(cases)} runs ends done with one emit and ret 0 '
         f'({shape_bad} otherwise)')
    line(t_hch == e_hch, f'the pass\'s tokens for the excerpt equal clang -E\'s: {len(t_hch)} tokens, {calls} macro calls')
    line(t_mini == e_mini, f'the pass\'s tokens for mini equal clang -E\'s: {len(t_mini)} tokens')
    line(names == ['rotl32', 'load32_le', 'store32_le', 'crypto_core_hchacha20'] and all(runs),
         f'each function of the excerpt is one run of tokens in clang -E of the pinned file: {dict(zip(names, runs))}')

    idx_hch = [k for k, (n, _) in enumerate(cases) if n == 'hch']
    idx_hchc = [k for k, (n, _) in enumerate(cases) if n == 'hchc']
    want = [v[2] for v in vectors]
    line([L[k] for k in idx_hch[:10]] == want, 'L gives libsodium\'s ten HChaCha20 vectors, with c = NULL')
    line(all(b[:10] == want for b in builds.values()), f'clang gives them on the pinned file, in {len(builds)} builds')
    line([L[k] for k in idx_hchc[:10]] == want, 'L gives them with c stated an array and holding "expand 32-byte k"')
    for name, b in builds.items():
        bad = sum(L[k] != b[j] for j, k in enumerate(idx_hch + idx_hchc))
        line(bad == 0, f'L equals clang {name} on {n_hch} runs with c = NULL and {n_hchc} with c an array ({bad} differ)')
    mini_idx = [k for k, (n, _) in enumerate(cases) if n.startswith('mini')]
    for opt, b in mini_builds.items():
        bad = sum(L[k] != b[j] for j, k in enumerate(mini_idx))
        line(bad == 0, f'mini: L equals clang {opt} on {len(mini_idx)} runs, p NULL and p an array ({bad} differ)')
    line(all(len(c) == 1 for c in costs.values()),
         'the cost of a run does not depend on the input: ' + ', '.join(f'{n} {sorted(c)}' for n, c in sorted(costs.items())))

    # Vacuity.
    line(runs_le == [True, False, False, True],
         f'vacuity: with -DNATIVE_LITTLE_ENDIAN load32_le and store32_le are other code, and the rest is the same: {dict(zip(names, runs_le))}')
    mut_same = sum(L[k] == mut[j] for j, k in enumerate(idx_hch + idx_hchc))
    line(mut_same == 0 and all(x != y for x, y in zip(mut[:10], want)),
         f'vacuity: with one rotation changed, clang fails every vector and differs from L on every run ({mut_same} equal)')
    line(e_hch_mut != t_hch and len(e_hch_mut) == len(t_hch), 'vacuity: the excerpt with that change has other tokens than the pass\'s')
    for st in ('minin', 'minip'):
        differ = sum(L[k] != mini_mut[j] for j, k in enumerate(mini_idx) if cases[k][0] == st)
        line(differ > 0, f'vacuity: mini with its rotation changed differs from L on {differ} runs of {st}')
    print(f'hchacha-diff: {fails} failed')
    return 1 if fails else 0


sys.exit(main())
