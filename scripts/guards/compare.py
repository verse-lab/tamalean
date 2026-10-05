"""Compare two fingerprints written by `scripts/guards/Fingerprint.lean`.

    python3 scripts/guards/compare.py old.tsv new.tsv [--types raw|norm]

Fails (exit status 1) when
* a compiled declaration the search or a model runs changed (beyond the numbering and order of
  its variables and the names of the specializations it calls), appeared or disappeared,
* the search's compiled code (models aside) comes from a module outside Lean and the engine
  library `Tamalean.Engine` (for a tree from before the one-root rename, `TamaleanEngine`, and
  from before the engine library existed, `TamaleanCore`),
* a theorem or definition depends on an axiom it did not depend on before, or
* with `--types raw` (or `norm`), a constant's type differs (after renaming Mathlib's
  multiset, finite-set and set API into Tamalean.Core, for `norm`; an auxiliary constant Lean
  generates, see `is_aux`, does not count, as its name is a number the two trees may assign
  differently).

Auxiliary constants are also compared by content (kind, type and value after renaming), and
the old contents no new constant has are listed for review.

Everything else that differs (definition values, theorem values, i.e. proof terms, types when
not checked, removed or added constants, axioms dropped) is listed for review.

To compare trees whose modules have different names, write the new tree's fingerprint with
`FP_MODULE_MAP` (see `Fingerprint.lean`), so that it uses the old tree's names, and with
`FP_NAME_MAP` for declarations that were private and no longer are.
"""

import collections
import sys

# The auxiliary constants of `Fingerprint.lean`'s `isAux`: matchers and their equations and
# splitters, abstracted proofs, `simp` and equation lemmas, auxiliary lemmas, sparse case
# analyses.  A module numbers them in the order it makes them.
AUX_NUMBERED = ('match_', '_proof_', 'proof_', '_simp_', 'eq_', '_sparseCasesOn_')
AUX_NAMES = ('eq_def', 'splitter', '_auxLemma')


def is_aux(name):
    for c in name.split('.'):
        if c in AUX_NAMES:
            return True
        for pre in AUX_NUMBERED:
            if c.startswith(pre) and all(p.isdigit() for p in c[len(pre):].split('_')):
                return True
    return False


# The proof library, as a fingerprint names it (for a tree from before the one-root rename, by
# its old name).
PROOF_LIB = ('Tamalean.Core', 'TamaleanCore')

AXIOMS = {1: 'Classical.choice', 2: 'propext', 4: 'Quot.sound', 8: 'sorryAx',
          16: 'Lean.ofReduceBool', 32: 'Lean.trustCompiler', 64: 'other', 128: 'Lean.ofReduceNat'}


def load(path):
    consts, ir, specs, mods = {}, {}, {}, set()
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        if f[0] == 'C':
            name, lib, kind, ty, val, nty, nval, ax = f[1:]
            consts[name] = dict(lib=lib, kind=kind, ty=ty, val=val, nty=nty, nval=nval,
                                ax=int(ax))
        elif f[0] == 'I':
            ir[f[1]] = (f[2], f[4], f[3], f[5])
        elif f[0] == 'S':
            specs[f[1]] = (f[2], f[4], f[5])
        elif f[0] == 'X':
            mods.add(f[1])
    return consts, ir, specs, mods


def axnames(mask):
    return '+'.join(v for k, v in AXIOMS.items() if mask & k) or 'none'


def show(title, names, limit=40):
    names = sorted(names)
    print(f'{title}: {len(names)}')
    for n in names[:limit]:
        print(f'    {n}')
    if len(names) > limit:
        print(f'    ... {len(names) - limit} more')


def main():
    args = sys.argv[1:]
    types = None
    if '--types' in args:
        i = args.index('--types')
        types = args[i + 1]
        del args[i:i + 2]
    (ca, ia, sa, ma), (cb, ib, sb, mb) = load(args[0]), load(args[1])
    fail = False

    print('== compiled code of the search and the models')
    print(f'IR closure: {len(ia)} -> {len(ib)} declarations, '
          f'{len(sa)} -> {len(sb)} compiler specializations')
    changed = [n for n in ia if n in ib and ia[n][3] != ib[n][3]]
    renamed = [n for n in ia if n in ib and ia[n][1] == ib[n][1] and ia[n][2] != ib[n][2]]
    renumbered = [n for n in ia if n in ib and ia[n][1] != ib[n][1] and ia[n][3] == ib[n][3]]
    show('  IR bodies changed', changed)
    print(f'  IR bodies equal up to the names of the specializations they call: {len(renamed)}')
    show('  IR bodies equal up to the numbering and order of variables (weak hash)', renumbered)
    moved = sorted(set(v[0] for v in sa.values()) ^ set(v[0] for v in sb.values()))
    show('  modules holding specializations, in one closure only', moved)
    show('  only in old', set(ia) - set(ib))
    show('  only in new', set(ib) - set(ia))
    if changed or set(ia) != set(ib):
        fail = True
    under = lambda m, p: m == p or m.startswith(p + '.')
    engine = next((e for e in ('Tamalean.Engine', 'TamaleanEngine')
                   if any(under(m, e) for m in mb)), 'TamaleanCore')
    foreign = [m for m in mb if m.split('.')[0] not in ('Init', 'Lean', 'Std')
               and not under(m, engine)]
    show(f'  modules outside Lean and {engine} in the search\'s closure', foreign)
    if foreign:
        fail = True
    core_mods = sorted(m for m in mb if under(m, engine))
    print(f'  {engine} modules in the search\'s new closure: {len(core_mods)}')

    print('== constants')
    common = [n for n in ca if n in cb]
    print(f'{len(ca)} -> {len(cb)} constants, {len(common)} in both')
    by_lib = collections.Counter(ca[n]['lib'] for n in set(ca) - set(cb))
    print(f'  only in old, by library: {dict(by_lib)}')
    show('  theorems only in old', [n for n in set(ca) - set(cb) if ca[n]['kind'] == 'thm'])
    by_lib = collections.Counter(cb[n]['lib'] for n in set(cb) - set(ca))
    print(f'  only in new, by library: {dict(by_lib)}')

    raw_ty = [n for n in common if ca[n]['ty'] != cb[n]['ty']]
    norm_ty = [n for n in common if ca[n]['nty'] != cb[n]['nty']]
    user_ty = [n for n in norm_ty if not is_aux(n)]
    print(f'  types differing: {len(raw_ty)} raw, {len(norm_ty)} after renaming, '
          f'{len(user_ty)} of them not auxiliary')
    print('    raw, by library: '
          f'{dict(collections.Counter(ca[n]["lib"] for n in raw_ty))}')
    show('  types differing after renaming', norm_ty, limit=80)
    if types == 'raw' and raw_ty:
        show('  FAIL: types differing', raw_ty)
        fail = True
    if types == 'norm' and user_ty:
        show('  FAIL: types differing after renaming, auxiliary constants aside', user_ty)
        fail = True

    proofs = [n for n in common if ca[n]['kind'] == 'thm' and ca[n]['nval'] != cb[n]['nval']]
    print(f'  theorem values (proof terms) differing after renaming: {len(proofs)}, by library: '
          f'{dict(collections.Counter(ca[n]["lib"] for n in proofs))}')
    show('  theorem values differing after renaming, downstream of Tamalean.Core',
         [n for n in proofs if ca[n]['lib'] not in PROOF_LIB])
    defs = [n for n in common if ca[n]['kind'] != 'thm']
    raw_val = [n for n in defs if ca[n]['val'] != cb[n]['val']]
    norm_val = [n for n in defs if ca[n]['nval'] != cb[n]['nval']]
    print(f'  definition values differing: {len(raw_val)} raw, {len(norm_val)} after renaming')
    show('  definition values differing after renaming, in the IR closure',
         [n for n in norm_val if n in ib])
    show('  definition values differing after renaming, downstream of Tamalean.Core',
         [n for n in norm_val if ca[n]['lib'] not in PROOF_LIB])

    key = lambda c: (c['kind'], c['nty'], c['nval'])
    ka = collections.Counter(key(ca[n]) for n in ca if is_aux(n))
    kb = collections.Counter(key(cb[n]) for n in cb if is_aux(n))
    missing = ka - kb
    print('== auxiliary constants, by content')
    print(f'  {sum(ka.values())} -> {sum(kb.values())}; old contents no new constant has: '
          f'{sum(missing.values())}; new contents: {sum((kb - ka).values())}')
    # a content the new tree has fewer copies of, named by the old constants the new tree lacks
    gone = [n for n in ca if is_aux(n) and key(ca[n]) in missing and n not in cb]
    gone += [n for n in ca if is_aux(n) and key(ca[n]) in missing and n in cb and
             key(cb[n]) != key(ca[n])]
    show('  auxiliary constants whose content the new tree has fewer copies of', gone)

    gained = [n for n in common if cb[n]['ax'] & ~ca[n]['ax'] and not is_aux(n)]
    lost = [n for n in common if ca[n]['ax'] & ~cb[n]['ax']]
    print('== axioms')
    print(f'  constants gaining an axiom (auxiliary constants aside): {len(gained)}')
    for n in sorted(gained)[:60]:
        print(f'    {n}: {axnames(ca[n]["ax"])} -> {axnames(cb[n]["ax"])}')
    if gained:
        fail = True
    changes = collections.Counter((axnames(ca[n]['ax']), axnames(cb[n]['ax'])) for n in lost)
    print(f'  constants losing an axiom: {len(lost)}')
    for (a, b), k in changes.most_common():
        print(f'    {k}: {a} -> {b}')
    untrusted = 8 | 16 | 32 | 64 | 128
    bad = [n for n in cb if cb[n]['ax'] & untrusted and
           not (n in ca and ca[n]['ax'] & untrusted == cb[n]['ax'] & untrusted)]
    show('  new uses of sorryAx, ofReduceBool, trustCompiler or other axioms', bad)
    if bad:
        fail = True

    print('RESULT:', 'FAIL' if fail else 'pass')
    sys.exit(1 if fail else 0)


if __name__ == '__main__':
    main()
