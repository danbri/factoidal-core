#!/usr/bin/env python3
"""List the functions whose generated C reads a big Nat literal from decimal text at every call.

Lean 4.33.1 emits `lean_cstr_to_nat("N")` for a `Nat` literal N of 2^32 or more. That call makes a
GMP number from the text, at every evaluation: about 40 ns on x86_64 (2026-11-09, record
docs/designissues/2026-11-09-foafnaut-perf-exploration.md). When the literal is part of a closed
term that the compiler moved into an `_init_` function, it is made once and costs nothing later.
When it stays in the body of a function, every call of that function pays for it. A `Float`
literal whose digits make a number of 2^32 or more (`4294967295.0` is 42949672950 and an exponent)
is such a literal too, followed by a call of `Float.ofScientific`.

This tool reads the C that `lake build` wrote (`.lake/build/ir`) and prints each site that is
not in an `_init_` function: file, function, literal. It reads no Lean source and runs nothing.

Upstream: https://github.com/leanprover/lean4/issues/16007. The repair for a hot site today: put
the constant in a definition of its own (`@[noinline] def twoPow53F : Float := 9007199254740992.0`,
made once when the module starts), or test a bound below 2^32 first.

  lean-literal-parse-audit.py [DIR_OR_FILE ...]      default: formal/lean4/.lake/build/ir
  lean-literal-parse-audit.py --count [DIR ...]      one line: sites, functions, files
  lean-literal-parse-audit.py --under PREFIX ...     only files whose path has PREFIX (e.g. L4Factoidal/JS/)
  lean-literal-parse-audit.py --conversions [DIR ...]
      the calls of `Float.ofNat` and `Float.ofInt` instead (C symbols `lean_float_of_nat`,
      `l_Float_ofInt`). In Lean 4.33.1 each such call reads 2^53 from text inside Lean core
      (`Float.ofScientific`), 40 to 45 ns. In a module that imports
      `L4Factoidal.Prim.FloatOfNat`, a call that the source writes as `Float.ofNat`,
      `Float.ofInt` or `n.toFloat`, and a `Float` literal with no decimal point, are the fast
      twins (its `csimp` theorems). So for a module with the import the count is 0, or the
      line names a route that the theorems do not reach: read the C and add a theorem. For a
      module without the import, the list is what the import would change.

  In `--float-literals` and `--conversions` the functions of the twins themselves are not
  listed: each calls its core function in its slow branch, by design.
  lean-literal-parse-audit.py --float-literals [DIR ...]
      the `Float` literals with a decimal point that the compiler left in the body of a
      function: the calls of `Float.ofScientific` (C symbol `l_Float_ofScientific`, printed as
      `core`) and of its twin `Prim.ofScientificFast` (printed as `twin`; a module that imports
      `L4Factoidal.Prim.FloatOfNat` calls the twin). Each line ends with what one evaluation
      costs:
        no parse    through the twin, mantissa below 2^32 and exponent at most 22: a few
                    machine operations; needs no repair
        parse       the fast case of `Float.ofScientific` with a decimal parse: 2^53 is read
                    from text (about 40 ns), and so is a mantissa of 2^32 or more. Every `core`
                    line with a mantissa below 2^53 and an exponent at most 22, and a `twin`
                    line whose mantissa is 2^32 or more
        slow case   exponent above 22, or mantissa of 2^53 or more: big number arithmetic at
                    every call, in core and in the twin (`1e300` in `WebPaint.cullCurve` was 85%
                    of a frame until commit 57fe3531d, 2026-11-09)
        ?           an argument is not a literal in the same function
      `lean_cstr_to_nat` does not appear for `1e300`, so the default mode does not list it.

  lean-literal-parse-audit.py --max N [--conversions | --float-literals] [DIR ...]
      the gate form: exit 1 when the count of the chosen mode is above N, and print one line
      that says so. The count is the number of sites (default mode), of conversion calls
      (`--conversions`), or of Float literals that cost something at each call, the `parse` plus
      the `slow case` lines (`--float-literals`). Without `--max` the tool lists and exits 0.
      tools/frame-budget.py reads the three counts (`--count`) and holds each to a budget.

Exit status: 0; 1 when `--max N` is given and the count is above N; 2 when a path does not exist
or holds no C file (an empty walk is an error, not a clean result).

What it cannot see: a literal that the C compiler folds or that Lean's compiler writes in
another form after a toolchain change. `python3 tools/test_lean_literal_parse_audit.py` compiles
a small Lean file with the pinned toolchain and checks that the tool finds the known sites
(a positive control). Run it after a toolchain change.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT = ROOT / 'formal' / 'lean4' / '.lake' / 'build' / 'ir'
FUNC = re.compile(r'^(?:static |LEAN_EXPORT )?[\w\* ]+?\b(\w+)\(.*\)\s*\{\s*$')
LIT = re.compile(r'lean_cstr_to_nat\("(\d+)"\)')
CONV = re.compile(r'= (lean_float_of_nat|l_Float_ofInt)\(')
SCI = re.compile(r'= (l_Float_ofScientific|lp_l4factoidal_L4Factoidal_Prim_ofScientificFast)\((\w+), (\w+), (\w+)\)')
# The twins of `L4Factoidal/Prim/FloatOfNat.lean`: each calls its core function in its slow branch.
TWIN_FUNCTIONS = ('lp_l4factoidal_L4Factoidal_Prim_natToFloat', 'lp_l4factoidal_L4Factoidal_Prim_intToFloat',
                  'lp_l4factoidal_L4Factoidal_Prim_ofScientificFast')
SET_NAT = re.compile(r'^\s*(\w+) = lean_unsigned_to_nat\((\d+)u\);')
SET_BIG = re.compile(r'^\s*(\w+) = lean_cstr_to_nat\("(\d+)"\);')
SET_BOOL = re.compile(r'^\s*(\w+) = ([01]);')


def sites(path):
    """(function, literal, line number, True when a Float.ofScientific call follows) for each site."""
    out = []
    fn = None
    lines = path.read_text(errors='replace').split('\n')
    for i, line in enumerate(lines):
        if line and not line[0].isspace():
            m = FUNC.match(line)
            if m:
                fn = m.group(1)
        m = LIT.search(line)
        if m and fn and not fn.startswith('_init_'):
            is_float = any('Float_ofScientific' in x for x in lines[i + 1:i + 3])
            out.append((fn, m.group(1), i + 1, is_float))
    return out


def conversions(path):
    """(function, 'Float.ofNat' or 'Float.ofInt', line number) for each call outside `_init_` code."""
    out = []
    fn = None
    for i, line in enumerate(path.read_text(errors='replace').split('\n')):
        if line and not line[0].isspace():
            m = FUNC.match(line)
            if m:
                fn = m.group(1)
        m = CONV.search(line)
        if m and fn and not fn.startswith('_init_') and not is_twin(fn):
            out.append((fn, 'Float.ofNat' if m.group(1) == 'lean_float_of_nat' else 'Float.ofInt', i + 1))
    return out


def is_twin(fn):
    """True for a twin of `Prim/FloatOfNat.lean` and its boxed or reduced copies."""
    return any(fn == t or fn.startswith(t + '___') for t in TWIN_FUNCTIONS)


def float_literals(path):
    """(function, mantissa, sign, exponent, line number, 'core' or 'twin') for each call of
    `Float.ofScientific` or of its twin outside `_init_` code and outside the twins. An argument
    is an int when the same function sets it from a literal, else None."""
    out = []
    fn = None
    known = {}
    for i, line in enumerate(path.read_text(errors='replace').split('\n')):
        if line and not line[0].isspace():
            m = FUNC.match(line)
            if m:
                fn = m.group(1)
                known = {}
        for pattern in (SET_NAT, SET_BIG, SET_BOOL):
            m = pattern.match(line)
            if m:
                known[m.group(1)] = int(m.group(2))
        m = SCI.search(line)
        if m and fn and not fn.startswith('_init_') and not is_twin(fn):
            callee = 'core' if m.group(1) == 'l_Float_ofScientific' else 'twin'
            out.append((fn, known.get(m.group(2)), known.get(m.group(3)), known.get(m.group(4)), i + 1, callee))
    return out


def literal_text(mantissa, sign, exponent, callee='core'):
    """The literal as `MeE` or `Me-E`, with `?` for a part that is not known; and what one
    evaluation costs: `no parse`, `parse`, `slow case` or `?` (see the header)."""
    if mantissa is None or exponent is None:
        case = '?'
    elif mantissa >= 2 ** 53 or exponent > 22:
        case = 'slow case'
    elif callee == 'twin' and mantissa <= 4294967295:
        case = 'no parse'
    else:
        case = 'parse'
    text = '%se%s%s' % ('?' if mantissa is None else mantissa,
                        '?' if sign is None else ('-' if sign else ''),
                        '?' if exponent is None else exponent)
    return text, case


def short(fn):
    return re.sub(r'^lp_\w+?_(?=L4Factoidal_|[A-Z])', '', re.sub(r'^l_', '', fn))


def over_limit(count, limit, what):
    """Exit status for `--max N`: 1 (with a line on standard error) when COUNT is above LIMIT."""
    if limit is not None and count > limit:
        print('FAIL: %d %s, above the limit of %d' % (count, what, limit), file=sys.stderr)
        return 1
    return 0


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    count = '--count' in args
    limit = None
    if '--max' in args:
        i = args.index('--max')
        try:
            limit = int(args[i + 1])
        except (IndexError, ValueError):
            print('--max needs a whole number', file=sys.stderr)
            return 2
        del args[i:i + 2]
    under = None
    if '--under' in args:
        under = args[args.index('--under') + 1]
        del args[args.index('--under'):args.index('--under') + 2]
    paths = [Path(a) for a in args if not a.startswith('--')] or [DEFAULT]
    files = []
    for p in paths:
        if p.is_dir():
            files += sorted(p.rglob('*.c'))
        elif p.is_file():
            files.append(p)
        else:
            print('no such path: %s (run `lake build` in formal/lean4 first)' % p, file=sys.stderr)
            return 2
    if under:
        files = [f for f in files if under in str(f)]
    if not files:
        print('no C file found', file=sys.stderr)
        return 2
    if '--conversions' in args:
        per_file = {}
        total = 0
        for f in files:
            found = conversions(f)
            if found:
                per_file[str(f)] = found
                total += len(found)
        base = str(DEFAULT) + '/'
        if not count:
            for f, found in sorted(per_file.items(), key=lambda kv: -len(kv[1])):
                fns = sorted({short(fn) for fn, _, _ in found})
                print('%5d  %s  (%s%s)' % (len(found), f.replace(base, ''), ', '.join(fns[:3]), ', ...' if len(fns) > 3 else ''))
        print('%d calls of Float.ofNat or Float.ofInt outside init code, in %d files (%d C files read)'
              % (total, len(per_file), len(files)))
        return over_limit(total, limit, 'calls of Float.ofNat or Float.ofInt')
    if '--float-literals' in args:
        base = str(DEFAULT) + '/'
        total = core = 0
        cases = {'no parse': 0, 'parse': 0, 'slow case': 0, '?': 0}
        with_calls = set()
        for f in files:
            for fn, mantissa, sign, exponent, line, callee in float_literals(f):
                text, case = literal_text(mantissa, sign, exponent, callee)
                total += 1
                cases[case] += 1
                core += callee == 'core'
                with_calls.add(str(f))
                if not count:
                    print('%s:%d  %s  %s  %s  %s' % (str(f).replace(base, ''), line, short(fn), text, callee, case))
        print('%d Float literals converted outside init code (%d core, %d twin): %d slow case, %d parse, '
              '%d no parse, %d not known; in %d files (%d C files read)'
              % (total, core, total - core, cases['slow case'], cases['parse'], cases['no parse'], cases['?'],
                 len(with_calls), len(files)))
        return over_limit(cases['parse'] + cases['slow case'], limit, 'Float literals that parse or take the slow case')
    rows = []
    for f in files:
        for fn, lit, line, is_float in sites(f):
            rows.append((str(f), short(fn), lit, line, is_float))
    if count:
        print('%d sites in %d functions of %d files (%d C files read)'
              % (len(rows), len({(r[0], r[1]) for r in rows}), len({r[0] for r in rows}), len(files)))
        return over_limit(len(rows), limit, 'sites')
    base = str(DEFAULT) + '/'
    for f, fn, lit, line, is_float in rows:
        print('%s:%d  %s  %s%s' % (f.replace(base, ''), line, fn, lit, '  (Float literal)' if is_float else ''))
    print('%d sites in %d functions of %d files (%d C files read)'
          % (len(rows), len({(r[0], r[1]) for r in rows}), len({r[0] for r in rows}), len(files)))
    return over_limit(len(rows), limit, 'sites')


if __name__ == '__main__':
    sys.exit(main())
