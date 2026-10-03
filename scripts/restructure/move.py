#!/usr/bin/env python3
"""Move Tamalean's modules into one folder per semantic layer, rename `TamaleanTheories`, and
move every library under one root `Tamalean/`.

The moves are pure renames, generated from a table (`module-map.tsv`, next to this script), so
the commits they produce can be regenerated on any new base instead of rebased:

    git reset --hard <base>
    python3 scripts/restructure/move.py --phase core --apply --commit
    python3 scripts/restructure/move.py --phase theories --apply --commit
    python3 scripts/restructure/move.py --phase engine --apply
    python3 scripts/restructure/move.py --phase root --apply --commit
    python3 scripts/restructure/move.py --phase test --apply --commit

Phases, one commit each:

* `core`: `git mv` every `TamaleanCore` module into its folder (`TamaleanCore/<Layer>/X.lean`,
  `TamaleanCore/Proof/<Sub>/X.lean`); rewrite the module names on every `import` line; and, in
  Markdown and in Lean comments only, rewrite `TamaleanCore/X.lean` paths (a `:line` suffix is
  kept), dotted module names that name nothing but a module (`TamaleanCore.Rewrite`, not
  `TamaleanCore.Refutation`, which is also a namespace), and bare `X.lean` citations of a
  module whose file name changes.  Import blocks keep their length, so no line citation moves.
* `theories`: `git mv TamaleanTheories Theories` and its root file, move each single-file theory
  into a folder of its own with a new umbrella module, and replace the word `TamaleanTheories`
  by `Theories` in every tracked text file: imports, namespaces, qualified names, the
  frontend's emitted text, the lakefile, the scripts and the docs.  The files of this script
  are left alone.
* `engine`: `git mv` every module of the engine library, `TamaleanCore/<Layer>/X.lean`, to
  `TamaleanEngine/<Layer>/X.lean` (table `engine-map.tsv`), create the library root
  `TamaleanEngine.lean`, and rewrite module names on `import` lines and, in Markdown and in Lean
  comments, paths and module-only dotted names, as `core` does.  Namespaces do not change: a
  declaration keeps its full name.
* `root`: move every library under one folder `Tamalean/` (table `root-map.tsv`: an old root
  and its new prefix, such as `TamaleanCore` and `Tamalean.Core`).  An old root named a
  library, its folder, its root module and its namespace at once; the new prefix names them
  all again, the folder as a path.  The phase `git mv`s each library's folder and root module,
  and rewrites, in every tracked text file but this script's own (Lean code and comments,
  Markdown, the lakefile, the CI workflow, the scripts, the `.spthy` fixtures' comments), every
  path whose first folder is an old root (`TamaleanCore/X.lean`, and `TamaleanCore.lean`) and
  every name whose root is one, dotted or bare: imports, `namespace`/`end`/`open`, qualified
  names, name literals, the frontend's emitted text, library names.  A module that moves deeper
  reads a `tamarin_theory_file "../x"` through as many more `../`.  The CI step that checks the
  engine's imports gets its folder and its module prefix in a regular expression
  (`EXACT_EDITS`).  Unlike the other phases it runs on a tree whose only changes are this
  script's own files, so that its commit can carry the script.

* `test`: move the tests into the test library `Tamalean.Test` (table `test-map.tsv`: an old
  name and its new one).  A row whose old name is a module `git mv`s it, and a row whose old name
  is a library root moves the library's folder and drops its root module.  Every row renames its
  old name, dotted, in the Lean files, the scripts and the `.spthy` fixtures: imports,
  namespaces, qualified names and the names `#guard_msgs` expectations print; and the paths of
  the moved files.  The roots of the libraries that stay stop importing what moved, and the phase
  writes the test library's root `Tamalean/Test.lean`.  Edits no rule makes are listed in
  `TEST_EDITS`: the lakefile, the CI workflow, the fingerprint, and the few tests that resolved a
  name relative to the case study's namespace.  The Markdown documents are left to their own
  commit.

Without `--apply` the script prints what it would do and changes nothing.  It refuses to run
on a tree with uncommitted changes, on a tree the table does not cover (a rebase brought a new
module), or on a tree the phase was already applied to.

`--fp-prefixes PATH` writes the root phase's table as `FP_PREFIX_MAP` reads it: every new
prefix with the old one, for module and declaration names alike.

`--fp-map PATH` writes the table `scripts/guards/Fingerprint.lean` reads as `FP_MODULE_MAP`:
every new module name with the old one, for the phases of the table given (`--map`), so that a
fingerprint of the moved tree can be compared with one of the tree before it.
"""

import argparse
import collections
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
IMPORT_RE = re.compile(r'^(\s*(?:public\s+)?(?:meta\s+)?import\s+)([^-]*?)(\s*(?:--.*)?)$')
TEXT_EXT = ('.lean', '.md', '.toml', '.py', '.yml', '.yaml')
CORE, OLD_THEORIES, NEW_THEORIES = 'TamaleanCore', 'TamaleanTheories', 'Theories'


def git(repo, *args, check=True):
    return subprocess.run(['git', '-C', repo, *args], capture_output=True, text=True,
                          check=check).stdout


def tracked(repo):
    return [f for f in git(repo, 'ls-files').split('\n') if f]


def mod_path(mod):
    return mod.replace('.', '/') + '.lean'


def path_mod(path):
    return path[:-len('.lean')].replace('/', '.')


def own_files(repo):
    """This script and its table, relative to the repository (left out of every rewrite)."""
    rel = os.path.relpath(HERE, os.path.abspath(repo))
    return rel if not rel.startswith('..') else None


def read_map(path):
    """Rows `(old, new, imports)`; `old` is `-` for a new module, `imports` its import list."""
    rows = []
    with open(path, encoding='utf-8') as fh:
        for n, line in enumerate(fh, 1):
            line = line.rstrip('\n')
            if not line.strip() or line.startswith('#'):
                continue
            cells = line.split('\t')
            if len(cells) not in (2, 3):
                sys.exit(f'{path}:{n}: expected old, new and optionally imports')
            old, new = cells[0].strip(), cells[1].strip()
            imports = cells[2].split() if len(cells) == 3 else []
            rows.append((old, new, imports))
    olds = collections.Counter(o for o, _, _ in rows if o != '-')
    news = collections.Counter(n for _, n, _ in rows)
    dup = [m for m, k in (olds + news).items() if k > 1 and (olds[m] > 1 or news[m] > 1)]
    if dup:
        sys.exit(f'{path}: modules listed twice: {dup}')
    return rows


# ------------------------------------------------------------------------------------------
# Names that are more than a module
# ------------------------------------------------------------------------------------------

DECL_RE = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|'
                     r'nonrec)\s+)*(?:class\s+inductive|class|structure|inductive|def|abbrev|'
                     r'theorem|lemma|instance|opaque|axiom)\s+([^\s:({\[]+)')
NS_RE = re.compile(r'^\s*namespace\s+(\S+)')
SECTION_RE = re.compile(r'^\s*(?:(?:public|noncomputable)\s+)*(?:section|mutual)\b\s*(\S*)')
END_RE = re.compile(r'^\s*end\b\s*(\S*)')


def declared_names(repo, files, lib):
    """Every namespace and declaration of library `lib`, with all their prefixes.  A dotted name
    among them is a reference to a namespace or a declaration, whether or not a module has the
    same name, so the rewrite leaves it alone."""
    out = set()
    for f in files:
        if not (f.startswith(lib) and f.endswith('.lean')):
            continue
        stack = []                       # ('ns', [components]) or ('sec', name)
        with open(os.path.join(repo, f), encoding='utf-8') as fh:
            text = fh.read()
        code = ''.join(re.sub(r'[^\n]', ' ', seg) if is_comment else seg
                       for is_comment, seg in comment_segments(text))
        for line in code.split('\n'):
            m = NS_RE.match(line)
            if m:
                stack.append(('ns', m.group(1).split('.')))
                continue
            m = SECTION_RE.match(line)
            if m:
                stack.append(('sec', m.group(1)))
                continue
            m = END_RE.match(line)
            if m and stack:
                stack.pop()
                continue
            m = DECL_RE.match(line)
            if m:
                name = m.group(1)
                ns = [c for kind, cs in stack if kind == 'ns' for c in cs]
                full = name[len('_root_.'):].split('.') if name.startswith('_root_.') \
                    else ns + name.split('.')
                for k in range(1, len(full) + 1):
                    out.add('.'.join(full[:k]))
            ns = [c for kind, cs in stack if kind == 'ns' for c in cs]
            for k in range(1, len(ns) + 1):
                out.add('.'.join(ns[:k]))
    return out


# ------------------------------------------------------------------------------------------
# Text rewriting (pure functions)
# ------------------------------------------------------------------------------------------

def rewrite_imports(text, table):
    """Rewrite the module names on `import` lines; the line count never changes."""
    out, changed = [], 0
    for line in text.split('\n'):
        m = IMPORT_RE.match(line)
        if m:
            toks = m.group(2).split()
            new = [table.get(t, t) for t in toks]
            if new != toks:
                changed += 1
                line = m.group(1) + ' '.join(new) + m.group(3)
        out.append(line)
    return '\n'.join(out), changed


PATH_RE = re.compile(r'(?<![A-Za-z0-9_.])TamaleanCore/([A-Za-z0-9_/]+)\.lean')
DOT_RE = re.compile(r'(?<![A-Za-z0-9_.])TamaleanCore(?:\.[A-Za-z0-9_]+)+')


def bare_re(base):
    return re.compile(r'(?<![A-Za-z0-9_/.])' + re.escape(base) + r'\.lean')


def comment_segments(text):
    """Split Lean source into (is_comment, text) segments: `--` and nested `/- -/` comments,
    doc comments included; string literals are code."""
    segments, i, n, depth, start = [], 0, len(text), 0, 0
    while i < n:
        if text.startswith('/-', i):
            if depth == 0:
                segments.append((False, text[start:i]))
                start = i
            depth += 1
            i += 2
            continue
        if depth and text.startswith('-/', i):
            depth -= 1
            i += 2
            if depth == 0:
                segments.append((True, text[start:i]))
                start = i
            continue
        if depth == 0 and text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            segments.append((False, text[start:i]))
            segments.append((True, text[i:j]))
            start = i = j
            continue
        if depth == 0 and text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            i = j + 1
            continue
        if depth == 0 and text[i] == "'" and i + 2 < n and (text[i + 2] == "'" or text[i + 1] == '\\'):
            i += 3 if text[i + 2] == "'" else 4    # a character literal such as '"'
            continue
        i += 1
    segments.append((depth > 0, text[start:]))
    return segments


def rewrite_doc_refs(text, table, not_modules, renamed_bases, lean):
    """Paths, module-only dotted names and bare citations of renamed files.  In a Lean file only
    comments are touched: a dotted name in code is a namespace or a declaration."""
    def fix_path(m):
        new = table.get(CORE + '.' + m.group(1).replace('/', '.'))
        return mod_path(new) if new else m.group(0)

    def fix_dot(m):
        name = m.group(0)
        return table[name] if name in table and name not in not_modules else name

    def fix(seg):
        seg = DOT_RE.sub(fix_dot, PATH_RE.sub(fix_path, seg))
        for old, new in renamed_bases.items():
            seg = bare_re(old).sub(new + '.lean', seg)
        return seg

    if not lean:
        return fix(text)
    return ''.join(fix(seg) if is_comment else seg for is_comment, seg in comment_segments(text))


def rename_theories(text):
    return re.sub(r'(?<![A-Za-z0-9_])' + OLD_THEORIES + r'(?![A-Za-z0-9_])', NEW_THEORIES, text)


# ------------------------------------------------------------------------------------------
# The phases
# ------------------------------------------------------------------------------------------

def core_table(rows):
    return {o: n for o, n, _ in rows if o.split('.')[0] == CORE and o != '-' and o != n}


def theories_rows(rows):
    return [(o, n, i) for o, n, i in rows if n.split('.')[0] == NEW_THEORIES]


def text_files(repo, files):
    skip = own_files(repo)
    return [f for f in files if f.endswith(TEXT_EXT) and f != 'lake-manifest.json'
            and not (skip and f.startswith(skip + '/'))]


def preflight(repo, rows, phase):
    if git(repo, 'status', '--porcelain', '--untracked-files=no').strip():
        sys.exit('refusing: the working tree has uncommitted changes')
    files = tracked(repo)
    mods = {path_mod(f) for f in files if f.endswith('.lean')}
    if phase == 'core':
        mapped = {o for o, _, _ in rows if o.split('.')[0] == CORE}
        targets = {n for o, n, _ in rows if o in mapped and o != n}
        if targets & mods:
            sys.exit(f'refusing: already moved ({sorted(targets & mods)[:3]} exist)')
        core = {m for m in mods if m.split('.')[0] == CORE}
        if core - mapped:
            sys.exit(f'refusing: modules the table does not cover: {sorted(core - mapped)}')
        if mapped - core:
            sys.exit(f'refusing: the table lists modules the tree does not have: '
                     f'{sorted(mapped - core)}')
    else:
        if any(m.split('.')[0] == NEW_THEORIES for m in mods):
            sys.exit('refusing: `Theories` already exists')
        old = {m for m in mods if m.split('.')[0] == OLD_THEORIES}
        mapped = {o for o, _, _ in theories_rows(rows) if o != '-'}
        if old - mapped:
            sys.exit(f'refusing: modules the table does not cover: {sorted(old - mapped)}')
        if mapped - old:
            sys.exit(f'refusing: the table lists modules the tree does not have: '
                     f'{sorted(mapped - old)}')
    return files


def write(repo, f, text, apply):
    if apply:
        with open(os.path.join(repo, f), 'w', encoding='utf-8') as fh:
            fh.write(text)


def phase_core(repo, rows, apply, verbose):
    files = preflight(repo, rows, 'core')
    table = core_table(rows)
    not_modules = declared_names(repo, files, CORE)
    bases = collections.Counter(m.split('.')[-1] for m in table.values())
    renamed_bases = {o.split('.')[-1]: n.split('.')[-1] for o, n in table.items()
                     if o.split('.')[-1] != n.split('.')[-1]}
    for old, new in renamed_bases.items():
        # a bare `old.lean` is rewritten only if no other core module is still called `old`
        if bases[old]:
            sys.exit(f'refusing: the file name {old}.lean stays in use, so a bare citation of it '
                     'is ambiguous')
    for old, new in sorted(table.items()):
        src, dst = mod_path(old), mod_path(new)
        print(f'git mv {src} {dst}')
        if apply:
            os.makedirs(os.path.join(repo, os.path.dirname(dst)), exist_ok=True)
            git(repo, 'mv', src, dst)
    stats = collections.Counter()
    for f in text_files(repo, tracked(repo) if apply else files):
        with open(os.path.join(repo, f), encoding='utf-8') as fh:
            text = fh.read()
        new = text
        if f.endswith('.lean'):
            new, k = rewrite_imports(new, table)
            stats['import lines'] += k
        imported = new
        new = rewrite_doc_refs(new, table, not_modules, renamed_bases, lean=f.endswith('.lean'))
        if new != text:
            stats['files changed'] += 1
            for k, (a, b) in enumerate(zip(imported.split('\n'), new.split('\n')), 1):
                if a != b:
                    stats['doc and comment lines'] += 1
                    if verbose:
                        print(f'{f}:{k}: {b.strip()}')
            write(repo, f, new, apply)
    print(dict(stats))


def phase_theories(repo, rows, apply, verbose):
    files = preflight(repo, rows, 'theories')
    steps = [(OLD_THEORIES, NEW_THEORIES), (OLD_THEORIES + '.lean', NEW_THEORIES + '.lean')]
    for old, new, _ in theories_rows(rows):          # a theory's own folder
        if old == '-':
            continue
        plain = NEW_THEORIES + old[len(OLD_THEORIES):]
        if new != plain:
            steps.append((mod_path(plain), mod_path(new)))
    for src, dst in steps:
        print(f'git mv {src} {dst}')
        if apply:
            os.makedirs(os.path.join(repo, os.path.dirname(dst) or '.'), exist_ok=True)
            git(repo, 'mv', src, dst)
    created = []
    for old, new, imports in theories_rows(rows):
        if old != '-':
            continue
        body = ''.join(f'import {m}\n' for m in imports)
        print(f'create {mod_path(new)}: {" ".join(imports)}')
        if apply:
            write(repo, mod_path(new), body, apply)
            git(repo, 'add', mod_path(new))
        created.append(mod_path(new))
    stats = collections.Counter()
    for f in text_files(repo, tracked(repo) if apply else files):
        if f in created:
            continue
        with open(os.path.join(repo, f), encoding='utf-8') as fh:
            text = fh.read()
        new = rename_theories(text)
        if new != text:
            stats['files'] += 1
            stats['lines'] += sum(1 for a, b in zip(text.split('\n'), new.split('\n')) if a != b)
            if verbose:
                print(f'rename in {f}')
            write(repo, f, new, apply)
    print(f'{OLD_THEORIES} -> {NEW_THEORIES}: {dict(stats)}')


ENGINE = 'TamaleanEngine'


def phase_engine(repo, rows, apply, verbose):
    if git(repo, 'status', '--porcelain', '--untracked-files=no').strip():
        sys.exit('refusing: the working tree has uncommitted changes')
    files = tracked(repo)
    mods = {path_mod(f) for f in files if f.endswith('.lean')}
    moves = [(o, n) for o, n, _ in rows if o != '-' and o != n]
    missing = [o for o, _ in moves if o not in mods]
    if missing:
        sys.exit(f'refusing: the table lists modules the tree does not have: {missing[:3]}')
    present = [n for _, n in moves if n in mods]
    if present:
        sys.exit(f'refusing: already moved ({present[:3]} exist)')
    if any(n.split('.')[0] != ENGINE or o.split('.')[0] != CORE for o, n in moves):
        sys.exit('refusing: every move goes from TamaleanCore to TamaleanEngine')
    table = dict(moves)
    not_modules = declared_names(repo, files, CORE)
    for old, new in sorted(table.items()):
        src, dst = mod_path(old), mod_path(new)
        print(f'git mv {src} {dst}')
        if apply:
            os.makedirs(os.path.join(repo, os.path.dirname(dst)), exist_ok=True)
            git(repo, 'mv', src, dst)
    created = []
    for old, new, imports in rows:
        if old != '-':
            continue
        body = ''.join(f'import {m}\n' for m in imports)
        print(f'create {mod_path(new)}: {len(imports)} imports')
        write(repo, mod_path(new), body, apply)
        if apply:
            git(repo, 'add', mod_path(new))
        created.append(mod_path(new))
    stats = collections.Counter()
    for f in text_files(repo, tracked(repo) if apply else files):
        if f in created:
            continue
        with open(os.path.join(repo, f), encoding='utf-8') as fh:
            text = fh.read()
        new = text
        if f.endswith('.lean'):
            new, k = rewrite_imports(new, table)
            stats['import lines'] += k
        imported = new
        new = rewrite_doc_refs(new, table, not_modules, {}, lean=f.endswith('.lean'))
        if new != text:
            stats['files changed'] += 1
            for k, (a, b) in enumerate(zip(imported.split('\n'), new.split('\n')), 1):
                if a != b:
                    stats['doc and comment lines'] += 1
                    if verbose:
                        print(f'{f}:{k}: {b.strip()}')
            write(repo, f, new, apply)
    print(dict(stats))


def write_fp_map(rows, path):
    """New module -> old module, as the moved tree and the tree before it name them."""
    pairs = sorted((n, o) for o, n, _ in rows if o != '-' and o != n)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write('# new_module\told_module\n')
        for new, old in pairs:
            fh.write(f'{new}\t{old}\n')
    print(f'wrote {len(pairs)} module pairs to {path}')


# ------------------------------------------------------------------------------------------
# The one-root rename
# ------------------------------------------------------------------------------------------

ROOT_MAP = os.path.join(HERE, 'root-map.tsv')
NEW_ROOT = 'Tamalean'
# Before a renamed name: no name character, `.`, `/` or `-`, except in `_root_.X`; a `'` only
# inside a name (a message quotes a name as `'X'`).
BEFORE = r"(?:(?<=_root_\.)|(?<![A-Za-z0-9_./-])(?<![A-Za-z0-9_]'))"
# The root phase also rewrites the comments of the `.spthy` test fixtures.
ROOT_TEXT_EXT = TEXT_EXT + ('.spthy',)
# Edits no rule makes, made before the rules: the CI step that checks the engine's imports names
# its folder and writes its module prefix in a regular expression.  Each must apply exactly once.
EXACT_EDITS = [
    ('.github/workflows/lean_action_ci.yml', 'find TamaleanEngine -name', 'find Tamalean/Engine -name'),
    ('.github/workflows/lean_action_ci.yml', '|ProofWidgets|TamaleanEngine)(\\.|$)',
     '|ProofWidgets|Tamalean\\.Engine)(\\.|$)'),
]


def read_roots(path):
    """Rows `(old root, new prefix)`."""
    rows = []
    with open(path, encoding='utf-8') as fh:
        for n, line in enumerate(fh, 1):
            line = line.rstrip('\n')
            if not line.strip() or line.startswith('#'):
                continue
            cells = [c.strip() for c in line.split('\t')]
            if len(cells) != 2 or '.' in cells[0] or not cells[1].startswith(NEW_ROOT + '.'):
                sys.exit(f'{path}:{n}: expected an old root and a new prefix under {NEW_ROOT}')
            rows.append((cells[0], cells[1]))
    return rows


def root_rules(roots):
    """Rewrite every name whose root is an old root: a path (`TamaleanCore/X.lean`, and the
    root module's file `TamaleanCore.lean`) gets the new folder, and a name, dotted or bare
    (a module, a namespace, a declaration, a name literal, a library), the new prefix."""
    alt = '|'.join(re.escape(o) for o, _ in sorted(roots, key=lambda r: -len(r[0])))
    new = dict(roots)
    path_re = re.compile(BEFORE + r'(' + alt + r')(/|\.lean(?![A-Za-z0-9_]))')
    name_re = re.compile(BEFORE + r'(' + alt + r")(?![A-Za-z0-9_!?])")

    def rewrite(text, stats):
        def fix_path(m):
            stats['paths'] += 1
            return new[m.group(1)].replace('.', '/') + m.group(2)

        def fix_name(m):
            stats['names'] += 1
            return new[m.group(1)]
        return name_re.sub(fix_name, path_re.sub(fix_path, text))
    return rewrite


def relative_fix(text, delta):
    """`tamarin_theory_file "../x"` reads a file relative to the module: a module `delta`
    folders deeper needs `delta` more `../` to reach a file outside its own tree."""
    return re.sub(r'(tamarin_theory_file\s+")((?:\.\./)+)',
                  lambda m: m.group(1) + '../' * delta + m.group(2), text)


def phase_root(repo, rows, apply, verbose):
    own = own_files(repo)
    dirty = [l for l in git(repo, 'status', '--porcelain', '--untracked-files=no').split('\n')
             if l.strip() and not (own and l[3:].startswith(own + '/'))]
    if dirty:
        sys.exit('refusing: the working tree has uncommitted changes outside this script')
    files = tracked(repo)
    if any(f == NEW_ROOT + '.lean' or f.startswith(NEW_ROOT + '/') for f in files):
        sys.exit(f'refusing: {NEW_ROOT}/ or {NEW_ROOT}.lean exists (already applied?)')
    table = dict(rows)
    missing = [o for o in table if f'{o}.lean' not in files]
    if missing:
        sys.exit(f'refusing: the table lists roots the tree does not have: {missing}')

    def top(f):
        t = f.split('/')[0]
        return t[:-len('.lean')] if '/' not in f and t.endswith('.lean') else t
    stray = sorted(f for f in files if f.endswith('.lean') and not f.startswith('scripts/')
                   and top(f) not in table)
    if stray:
        sys.exit(f'refusing: Lean files outside every library the table covers: {stray[:5]}')
    # every tracked file: its path now, its path after the move, the library it moves with
    plan = [(f, table[top(f)].replace('.', '/') + f[len(top(f)):], top(f)) if top(f) in table
            else (f, f, None) for f in files]
    for old, new in rows:
        steps = [(f'{old}.lean', mod_path(new))]
        if any(f.startswith(old + '/') for f in files):
            steps.append((old, new.replace('.', '/')))
        for src, dst in steps:
            print(f'git mv {src} {dst}')
            if apply:
                os.makedirs(os.path.join(repo, os.path.dirname(dst)), exist_ok=True)
                git(repo, 'mv', src, dst)
    rewrite = root_rules(rows)
    stats = collections.Counter()
    for before, f, lib in plan:
        if not f.endswith(ROOT_TEXT_EXT) or f == 'lake-manifest.json' or \
                (own and f.startswith(own + '/')):
            continue
        with open(os.path.join(repo, f if apply else before), encoding='utf-8') as fh:
            text = fh.read()
        new = text
        for path, a, b in EXACT_EDITS:
            if path == f:
                if new.count(a) != 1:
                    sys.exit(f'refusing: {f} has {new.count(a)} copies of {a!r}, not one')
                new = new.replace(a, b)
                stats['exact edits'] += 1
        new = rewrite(new, stats)
        delta = table[lib].count('.') if lib else 0
        if f.endswith('.lean') and delta and re.search(r'tamarin_theory_file\s+"\.\./', new):
            new = relative_fix(new, delta)
            stats['relative paths'] += 1
        if new != text:
            stats['files changed'] += 1
            if verbose:
                for k, (a, b) in enumerate(zip(text.split('\n'), new.split('\n')), 1):
                    if a != b:
                        print(f'{f}:{k}: {b.strip()}')
            write(repo, f, new, apply)
    print(dict(stats))


# ------------------------------------------------------------------------------------------
# The test phase: the tests move to the test library
# ------------------------------------------------------------------------------------------

TEST_MAP = os.path.join(HERE, 'test-map.tsv')
TEST_ROOT = 'Tamalean.Test'
# The roots of the libraries that stay: they stop importing what moved.
STAYING_ROOTS = ['Tamalean/Engine.lean', 'Tamalean/Core.lean', 'Tamalean/Theories.lean',
                 'Tamalean/Examples/Minimal.lean', 'Tamalean/Examples/DH.lean',
                 'Tamalean/Examples/Xor.lean']
# Not a dotted name: before it no name character, `.`, `/` or `-`; after it no name character,
# and not `.lean` (a bare file name, which `TEST_EDITS` cites by its new path).
TEST_AFTER = r"(?![A-Za-z0-9_!?'])(?!\.lean(?![A-Za-z0-9_]))"
TEST_TEXT_EXT = ('.lean', '.spthy', '.py')
# Edits no rule makes, made before the rules, each exactly once, keyed by a file's path after the
# move: the lakefile, the CI workflow and the fingerprint name the test library; tests whose
# models were declared at the root move under their namespace; a test that resolved a case
# study's or another test's namespace relative to its own opens it; and a file name cited bare
# from another folder gets its path.
LAKE_SPTHY_OLD = '''# The `.spthy` files that `tamarin_theory_file` reads.  Lake does not see a file a command
# reads, so the library that reads them declares them: a change to one rebuilds its modules.
[[input_file]]
name = "minimal_spthy"
path = "minimal.spthy"
text = true

[[input_dir]]
name = "spthy_fixtures"
path = "Tamalean/Examples/Spthy/spthy"
text = true

[[lean_lib]]
name = "Tamalean.Examples.Spthy"
needs = ["minimal_spthy", "spthy_fixtures"]
'''
LAKE_TEST_NEW = '''# The tests: every module under `Tamalean/Test/`, which nothing outside it imports.  `lake test`
# builds them (`testDriver`, as in Mathlib and Batteries); `lake build` does not.
# Among them are the readers of the `.spthy` files that `tamarin_theory_file` reads.  Lake does
# not see a file a command reads, so the library declares them: a change to one rebuilds it.
[[input_file]]
name = "minimal_spthy"
path = "minimal.spthy"
text = true

[[input_dir]]
name = "spthy_fixtures"
path = "Tamalean/Test/Spthy/spthy"
text = true

[[lean_lib]]
name = "Tamalean.Test"
globs = ["Tamalean.Test.*"]
needs = ["minimal_spthy", "spthy_fixtures"]
'''
MIN_OPENS = ('open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker\n'
             '  Tamalean.Core.Refutation.Interactive\n')
TEST_EDITS = [
    ('lakefile.toml', ', "Tamalean.Theories", "Tamalean.Examples.Xor", "Tamalean.Examples.Spthy"]\n',
     ', "Tamalean.Theories", "Tamalean.Examples.Xor"]\ntestDriver = "Tamalean.Test"\n'),
    ('lakefile.toml', LAKE_SPTHY_OLD, LAKE_TEST_NEW),
    ('.github/workflows/lean_action_ci.yml', '      - uses: leanprover/lean-action@v1\n',
     '      # `lake build` builds the libraries, and `lake test` the test library `Tamalean.Test`.\n'
     '      - uses: leanprover/lean-action@v1\n        with:\n          test: true\n'),
    ('scripts/guards/Fingerprint.lean', 'import Tamalean.Examples.Spthy\n', 'import Tamalean.Test\n'),
    ('scripts/guards/Fingerprint.lean', 'Run from the repository root, after a full `lake build`:',
     'Run from the repository root, after `lake build` and `lake test`:'),
    ('scripts/guards/Fingerprint.lean', '`Tamalean.Examples.Xor, `Tamalean.Examples.Spthy]',
     '`Tamalean.Examples.Xor, `Tamalean.Test]'),
    ('Tamalean/Engine/Frontend/TamarinFile.lean',
     "listed in the library's `needs`), so that a change to one rebuilds that library's modules;\n"
     '`Tamalean.Examples.Spthy` does this for `minimal.spthy` and its test fixtures.  A module that reads a\n',
     "listed in the library's `needs`), so that a change to one rebuilds that library's modules;\n"
     '`Tamalean.Test` does this for `minimal.spthy` and its test fixtures.  A module that reads a\n'),
    # the models declared at the root move under the test's namespace
    ('Tamalean/Test/Attacker/XorGap.lean', 'namespace Tamalean.Examples.Minimal\n',
     'namespace Tamalean.Test.Attacker\n'),
    ('Tamalean/Test/Attacker/XorGap.lean', 'end Tamalean.Examples.Minimal\n', 'end Tamalean.Test.Attacker\n'),
    ('Tamalean/Test/Redundancy/DeconstructionFirst.lean', MIN_OPENS + '\n-- The attacker learns a key',
     MIN_OPENS + '  Tamalean.Examples.Minimal\n\nnamespace Tamalean.Examples.Minimal.DeconstructionFirst\n\n'
     '-- The attacker learns a key'),
    ('Tamalean/Test/Redundancy/DeconstructionFirst.lean',
     'end\n\nnamespace Tamalean.Examples.Minimal.DeconstructionFirst\n\n', 'end\n\n'),
    ('Tamalean/Test/Redundancy/FreshNames.lean', MIN_OPENS + '\n-- A model with `h`',
     MIN_OPENS + '  Tamalean.Examples.Minimal\n\nnamespace Tamalean.Examples.Minimal.FreshNames\n\n'
     '-- A model with `h`'),
    ('Tamalean/Test/Redundancy/FreshNames.lean', 'end\n\nnamespace Tamalean.Examples.Minimal.FreshNames\n\n',
     'end\n\n'),
    # names that resolved relative to the case study's namespace
    ('Tamalean/Test/Search/DeadEnds.lean', '\nopen Tamalean.Core\n',
     '\nopen Tamalean.Core Tamalean.Examples.Minimal Tamalean.Test.Attacker\n'),
    ('Tamalean/Test/Reuse/Lemmas.lean',
     'open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern\n',
     'open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK\n'
     '  Tamalean.Examples.Minimal.Pattern\n'),
    ('Tamalean/Test/Theories/DHGroundLayer.lean',
     'open Tamalean.Core Tamalean.Core.Normalization Tamalean.Examples.DH.DH\n',
     'open Tamalean.Core Tamalean.Core.Normalization Tamalean.Examples.DH Tamalean.Examples.DH.DH\n'),
    ('Tamalean/Test/Theories/DHObstacles.lean',
     'open Tamalean.Core Tamalean.Core.Normalization Tamalean.Examples.DH.DH\n',
     'open Tamalean.Core Tamalean.Core.Normalization Tamalean.Examples.DH Tamalean.Examples.DH.DH\n'),
    # file names cited bare, from another folder
    ('Tamalean/Examples/Minimal/SpthyLemmas.lean', '`RefutationPlans.lean`',
     '`Tamalean/Test/Checker/RefutationPlans.lean`'),
    ('Tamalean/Test/Tactics/InteractiveRefutation.lean', '`RefutationPlans.lean`',
     '`Tamalean/Test/Checker/RefutationPlans.lean`'),
    ('Tamalean/Test/Reuse/Lemmas.lean', '`Equalities.lean`', '`Tamalean/Test/DSL/Equalities.lean`'),
    ('Tamalean/Test/Reuse/CheckerDH.lean', '`LemmaReuse.lean`', '`LemmasDH.lean`'),
    ('Tamalean/Test/Reuse/LemmasDH.lean', '`ReuseChecker.lean`', '`CheckerDH.lean`'),
    ('Tamalean/Examples/DH/Lemmas.lean', '`GroundVerify.lean`', '`Tamalean/Test/Theories/DHGroundLayer.lean`'),
    ('Tamalean/Test/Tactics/Priority/AesopFirst.lean', '(see `TacticPriority.Check`)', '(see `Check.lean`)'),
    ('Tamalean/Test/Tactics/Priority/EngineFirst.lean', '(see `TacticPriority.Check`)', '(see `Check.lean`)'),
]
TEST_ROOT_DOC = '''/-!
# The test library

Everything that pins Tamalean's behaviour down and that nothing else builds on: regression
tests, demos and tripwires of the engine and the proof library, smoke tests of the generated
models, and the tests of the frontends, the checker, the search, the tactics and lemma reuse.
`lake test` builds it; `lake build` does not.  Its folders say what is tested.
-/
'''


def read_test_map(path):
    rows = []
    with open(path, encoding='utf-8') as fh:
        for n, line in enumerate(fh, 1):
            line = line.rstrip('\n')
            if not line.strip() or line.startswith('#'):
                continue
            cells = [c.strip() for c in line.split('\t')]
            if len(cells) != 2 or not cells[1].startswith(TEST_ROOT + '.'):
                sys.exit(f'{path}:{n}: expected an old name and a new name under {TEST_ROOT}')
            rows.append((cells[0], cells[1]))
    if len({o for o, _ in rows}) != len(rows):
        sys.exit(f'{path}: an old name is listed twice')
    return rows


def test_rules(rows, paths):
    """Rewrite moved paths (`paths`: old path or folder prefix -> new), then every dotted old
    name of the table, longest first."""
    new = dict(rows)
    alt = '|'.join(re.escape(o) for o in sorted(new, key=len, reverse=True))
    name_re = re.compile(BEFORE + r'(' + alt + r')' + TEST_AFTER)
    palt = '|'.join(re.escape(o) for o in sorted(paths, key=len, reverse=True))
    path_re = re.compile(r'(?<![A-Za-z0-9_./-])(' + palt + r')')

    def rewrite(text, stats):
        def fix_path(m):
            stats['paths'] += 1
            return paths[m.group(1)]

        def fix_name(m):
            stats['names'] += 1
            return new[m.group(1)]
        return name_re.sub(fix_name, path_re.sub(fix_path, text))
    return rewrite


def phase_test(repo, apply, verbose):
    own = own_files(repo)
    dirty = [l for l in git(repo, 'status', '--porcelain', '--untracked-files=no').split('\n')
             if l.strip() and not (own and l[3:].startswith(own + '/'))]
    if dirty:
        sys.exit('refusing: the working tree has uncommitted changes outside this script')
    files = tracked(repo)
    if any(f.startswith(TEST_ROOT.replace('.', '/') + '/') for f in files):
        sys.exit('refusing: Tamalean/Test/ exists (already applied?)')
    rows = read_test_map(TEST_MAP)
    moves, paths, tests = [], {}, []
    for old, new in rows:
        if mod_path(old) in files and any(f.startswith(old.replace('.', '/') + '/') for f in files):
            # a library root: its folder moves, its root module goes
            src, dst = old.replace('.', '/'), new.replace('.', '/')
            moves.append(('mv', src, dst))
            moves.append(('rm', mod_path(old), None))
            paths[src + '/'] = dst + '/'
            tests += [new + path_mod(f)[len(old):] for f in files
                      if f.startswith(src + '/') and f.endswith('.lean')]
        elif mod_path(old) in files:
            moves.append(('mv', mod_path(old), mod_path(new)))
            paths[mod_path(old)] = mod_path(new)
            tests.append(new)
    for kind, src, dst in moves:
        print(f'git {kind} {src}' + (f' {dst}' if dst else ''))
        if apply:
            if kind == 'mv':
                os.makedirs(os.path.join(repo, os.path.dirname(dst)), exist_ok=True)
                git(repo, 'mv', src, dst)
            else:
                git(repo, 'rm', '-q', src)
    moved = {s: d for k, s, d in moves if k == 'mv'}

    def after(f):
        for s, d in moved.items():
            if f == s or f.startswith(s + '/'):
                return d + f[len(s):]
        return f
    rewrite = test_rules(rows, paths)
    stats = collections.Counter()
    edits = collections.Counter()
    for before in files:
        f = after(before)
        if before in [s for k, s, d in moves if k == 'rm'] or (own and f.startswith(own + '/')):
            continue
        if not (f.endswith(TEST_TEXT_EXT) or f in {p for p, _, _ in TEST_EDITS}):
            continue
        with open(os.path.join(repo, f if apply else before), encoding='utf-8') as fh:
            text = fh.read()
        new = text
        for path, a, b in TEST_EDITS:
            if path == f:
                if new.count(a) != 1:
                    sys.exit(f'refusing: {f} has {new.count(a)} copies of {a!r}, not one')
                new = new.replace(a, b)
                edits[(path, a)] += 1
        if f.endswith(TEST_TEXT_EXT):
            new = rewrite(new, stats)
        if f in STAYING_ROOTS:
            new = re.sub(r'^import ' + re.escape(TEST_ROOT) + r'\..*\n', '', new, flags=re.M)
        if new != text:
            stats['files changed'] += 1
            if verbose:
                for k, (a, b) in enumerate(zip(text.split('\n'), new.split('\n')), 1):
                    if a != b:
                        print(f'{f}:{k}: {b.strip()}')
            write(repo, f, new, apply)
    unused = [(p, a) for p, a, _ in TEST_EDITS if not edits[(p, a)]]
    if unused:
        sys.exit(f'refusing: edits that apply nowhere: {unused[:3]}')
    root = ''.join(f'import {m}\n' for m in sorted(tests)) + '\n' + TEST_ROOT_DOC
    print(f'write {mod_path(TEST_ROOT)} ({len(tests)} modules)')
    write(repo, mod_path(TEST_ROOT), root, apply)
    if apply:
        git(repo, 'add', mod_path(TEST_ROOT))
    stats['exact edits'] = sum(edits.values())
    print(dict(stats))



def write_fp_prefixes(path, rows):
    """New prefix -> old prefix, of modules and of names, for `FP_PREFIX_MAP`."""
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write('# new_prefix\told_prefix\n')
        for old, new in rows:
            fh.write(f'{new}\t{old}\n')
    print(f'wrote {len(rows)} prefix pairs to {path}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--repo', default='.')
    ap.add_argument('--map', default=os.path.join(HERE, 'module-map.tsv'))
    ap.add_argument('--phase', choices=['core', 'theories', 'engine', 'root', 'test'])
    ap.add_argument('--apply', action='store_true')
    ap.add_argument('--commit', action='store_true')
    ap.add_argument('--fp-map', help='write the new -> old module table for the fingerprint')
    ap.add_argument('--fp-prefixes', help='write the new -> old prefix table of the root phase '
                    'for the fingerprint')
    ap.add_argument('--message', help='a file holding the commit message')
    ap.add_argument('--verbose', action='store_true', help='print every rewritten line')
    a = ap.parse_args()
    if a.phase == 'engine' and a.map == os.path.join(HERE, 'module-map.tsv'):
        a.map = os.path.join(HERE, 'engine-map.tsv')
    if a.fp_prefixes:
        write_fp_prefixes(a.fp_prefixes, read_roots(ROOT_MAP))
    if a.phase == 'root':
        phase_root(a.repo, read_roots(ROOT_MAP), a.apply, a.verbose)
    elif a.phase == 'test':
        phase_test(a.repo, a.apply, a.verbose)
    else:
        rows = read_map(a.map)
        if a.fp_map:
            write_fp_map(rows, a.fp_map)
        if not a.phase:
            return
        phase = {'core': phase_core, 'theories': phase_theories, 'engine': phase_engine}[a.phase]
        phase(a.repo, rows, a.apply, a.verbose)
    if a.apply and a.commit:
        git(a.repo, 'add', '-u')
        if a.phase == 'root':
            git(a.repo, 'add', os.path.relpath(ROOT_MAP, os.path.abspath(a.repo)))
        if a.phase == 'test':
            git(a.repo, 'add', os.path.relpath(TEST_MAP, os.path.abspath(a.repo)), mod_path(TEST_ROOT))
        if a.message:
            git(a.repo, 'commit', '-q', '-F', os.path.abspath(a.message))
        else:
            git(a.repo, 'commit', '-q', '-m', DEFAULT_MSG[a.phase])
        print(git(a.repo, 'log', '--oneline', '-1').strip())


DEFAULT_MSG = {'core': 'core: one folder per semantic layer\n\n'
                       'Generated by scripts/restructure/move.py --phase core.',
               'theories': 'theories: TamaleanTheories becomes Theories\n\n'
                           'Generated by scripts/restructure/move.py --phase theories.',
               'engine': 'engine: the engine modules move to TamaleanEngine\n\n'
                         'Generated by scripts/restructure/move.py --phase engine.',
               'root': 'restructure: every library moves under Tamalean/\n\n'
                       'Generated by scripts/restructure/move.py --phase root.',
               'test': 'tests: the tests move to the test library Tamalean.Test\n\n'
                       'Generated by scripts/restructure/move.py --phase test.'}

if __name__ == '__main__':
    main()
