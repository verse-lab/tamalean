#!/usr/bin/env python3
"""Compare the steps of a plan `certify` finds under `tamarinSmart` with Tamarin's saved proof.

Usage: compare.py [--check] TAMARIN_PROOF LEMMA LEAN_OUTPUT [INDEX]

* TAMARIN_PROOF holds the proof of LEMMA as `tamarin-prover --prove=LEMMA` saves it (the files in
  `proofs/` are such proofs, cut out of the saved theory);
* LEAN_OUTPUT holds the messages of `certify` runs with `set_option tamalean.certifyTrace true`:
  the output of `lake lean`, or a test file that pins them with `#guard_msgs`, such as
  `Tamalean/Test/Search/TamarinRanking.lean`; INDEX picks the plan when it has several (default 0).

Both proofs are read as trees: a step solves a goal and has one sub-tree per case.  Tamarin's
script is `solve( g )`, `case NAME`, `next` and `qed`.  The plan prints `solve( g )` for a move
that answers a goal Tamarin's ranking sees, and the move's kind in brackets for one Tamarin's
simplifier makes, which is left out here.

The walk follows Tamarin's steps in order.  At each, the plan's next step is compared with it, the
goals' variables erased (`shape`), where a variable of sort fresh or public stands for a name of
its sort only (`agree`: `KU(~n)` is not `KU(senc(…))`); where they differ and the plan's step has one case, that step is
one the plan has and Tamarin does not (`+`), and the walk goes on below it; a step of Tamarin's the
plan lacks is `-`; two steps with different goals where neither can be passed are `≠`, and the walk
stops there.  Where the goals agree (`=`), the cases are paired by the rules they add (Tamarin's
`c_f` is the construction `ku_f`), the others by position, and each pair is walked.  A goal the
plan has as `+` and Tamarin solves later on the same path is an order that differs, `↕`, and so
is a goal of Tamarin's that the plan does not take at that point but takes below the step it takes
instead (the walk stops there).  The last line counts the kinds.

What the kinds say about the ranking.  `=` and `≈` are the same choice.  `+` and `-` are steps one
tool has and the other does not, where the two constraint systems differ (a premise Tamarin's
precomputed source already holds, Tamarin's split of a Diffie-Hellman term, a source with other
cases); they say nothing about the order.  `≠` and `↕` are the ranking's: from the goals both
tools have, the two take different ones first.

With `--check`, the comparison also fails (exit status 1) where it has a `≠` or a `↕`, and names
the lemma and the step on standard error, with the steps and cases on the way down to it.  A run
of `certify` that printed no plan (out of fuel, say) fails with or without `--check`.
`compare-all.sh --check` runs it on every lemma and also fails where its output is not
`comparison.txt`, so that a new `+` or `-` shows in review.  CI runs that check on the plans
`Tamalean/Test/Search/TamarinRanking.lean` pins, which `lake test` keeps current.
"""

import re
import sys

SUBSCRIPT = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")


# ---------------------------------------------------------------------------------------------
# Terms: Tamarin's syntax (`a^b`, `a*b`, `<a, b, c>`) and the plan's (`exp(a, b)`, `<a, <b, c>>`)
# ---------------------------------------------------------------------------------------------

def tokenize(s):
    toks, i = [], 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c == "'":
            j = s.index("'", i + 1)
            toks.append(("pub", s[i:j + 1]))
            i = j + 1
        elif c in "~$?" or c.isalnum() or c == "_":
            j = i + 1
            if c in "~$" and s[j:j + 1] == "?":  # the plan's `~?8`, a metavariable of a sort
                j += 1
            while j < len(s) and (s[j].isalnum() or s[j] in "_."):
                j += 1
            toks.append(("name", s[i:j]))
            i = j
        else:
            toks.append(("sym", c))
            i += 1
    return toks


class TermParser:
    """Terms with `^` (exponentiation, tightest), `*` (product), `⊕` and `+` (sums), applications
    and tuples; a variable is a name not followed by `(`."""

    def __init__(self, toks):
        self.toks, self.i = toks, 0

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else ("eof", "")

    def take(self):
        t = self.peek()
        self.i += 1
        return t

    def term(self):
        return self.binary(["⊕", "+"], lambda: self.binary(["*"], self.power))

    def binary(self, ops, sub):
        left = sub()
        while self.peek() in [("sym", op) for op in ops]:
            op = self.take()[1]
            right = sub()
            name = {"*": "mult", "⊕": "xor", "+": "union"}[op]
            left = (name, [left, right])
        return left

    def power(self):
        base = self.atom()
        if self.peek() == ("sym", "^"):
            self.take()
            return ("exp", [base, self.power()])
        return base

    def atom(self):
        kind, v = self.take()
        if kind == "pub":
            return ("pub", v)
        if (kind, v) == ("sym", "<"):
            items = [self.term()]
            while self.peek() == ("sym", ","):
                self.take()
                items.append(self.term())
            self.take()  # >
            t = items[-1]
            for x in reversed(items[:-1]):
                t = ("pair", [x, t])
            return t
        if (kind, v) == ("sym", "("):
            t = self.term()
            self.take()  # )
            return t
        if kind == "name":
            if self.peek() == ("sym", "("):
                self.take()
                args = []
                if self.peek() != ("sym", ")"):
                    args.append(self.term())
                    while self.peek() == ("sym", ","):
                        self.take()
                        args.append(self.term())
                self.take()  # )
                return (v, args)
            return ("var", v)
        return ("?", v)


def flatten_pair(t):
    out = []
    while t[0] == "pair":
        out.append(t[1][0])
        t = t[1][1]
    out.append(t)
    return out


def flatten_ac(t, op):
    if t[0] == op:
        return [x for a in t[1] for x in flatten_ac(a, op)]
    return [t]


def parse_terms(s):
    p = TermParser(tokenize(s))
    out = [p.term()]
    while p.peek() == ("sym", ","):
        p.take()
        out.append(p.term())
    return out


def shape(goal):
    """The goal with its variables and slots erased, as a string."""
    return render(shape_tree(goal))


def term_tree(t, sorts=False):
    """The term with its variables erased: `_`, or with `sorts`, `_~` for one of sort fresh and
    `_$` for one of sort public, which stand for a name of their sort only."""
    kind, v = t
    if kind == "var":
        if sorts and v[:1] in ("~", "$"):
            return "_" + v[0]
        return "_"
    if kind == "pub":
        return v
    if kind == "pair":
        return ("<>", [term_tree(a, sorts) for a in flatten_pair(t)])
    if kind in ("mult", "xor", "union"):
        return (kind, sorted((term_tree(a, sorts) for a in flatten_ac(t, kind)), key=render))
    return (kind, [term_tree(a, sorts) for a in v])


def render(x):
    if isinstance(x, str):
        return x
    head, args = x
    if head == "<>":
        return "<" + ", ".join(render(a) for a in args) + ">"
    return head + "(" + ", ".join(render(a) for a in args) + ")"


def shape_tree(goal, sorts=False):
    """The goal as a tree: its kind and, for a fact, its name, its premise position and its
    terms with the variables erased (`term_tree`)."""
    g = goal.translate(SUBSCRIPT).strip()
    if "~~>" in g:
        return "chain"
    if "∥" in g:
        return "disjunction"
    if g.startswith("splitEqs"):
        return "split"
    m = re.match(r"^(!?)(\w+)\( (.*) \)\s*(?:▶(\d+)\s*\S*|@\s*\S+)?$", g)
    if not m:
        return g
    bang, fact, args, pos = m.groups()
    try:
        terms = [term_tree(t, sorts) for t in parse_terms(args)]
    except (IndexError, ValueError):
        return g
    return (f"{bang}{fact}" + (f" ▶{pos}" if pos is not None else ""), terms)


def agree(a, b):
    """The two trees agree where a variable (`_`) on either side stands for any term, and one of
    sort fresh or public (`_~`, `_$`) for a variable or a name of its sort: one goal is an
    instance of the other, as where one tool's system has a variable the other has
    instantiated.  A fresh name never agrees with an application: `KU(~n)` is not `KU(senc(…))`."""
    if a == "_" or b == "_":
        return True
    for x, y in ((a, b), (b, a)):
        if x in ("_~", "_$"):
            return y == x or (x == "_$" and isinstance(y, str) and y.startswith("'"))
    if isinstance(a, str) or isinstance(b, str):
        return a == b
    return a[0] == b[0] and len(a[1]) == len(b[1]) and all(agree(x, y) for x, y in zip(a[1], b[1]))


# ---------------------------------------------------------------------------------------------
# The two proofs as trees
# ---------------------------------------------------------------------------------------------

class Step:
    def __init__(self, goal):
        self.goal = goal
        self.cases = []  # [(name, [Step])]


def parse_tamarin(text, lemma):
    """The proof of `lemma` in a theory Tamarin saved, as a list of steps."""
    lines = text.splitlines()
    start = next(i for i, l in enumerate(lines) if re.match(rf"^lemma {re.escape(lemma)}\b", l))
    toks = []
    goal = None  # a goal over several lines
    for l in lines[start + 1:]:
        if re.match(r"^(lemma|end|rule|restriction)\b", l):
            break
        s = l.strip()
        ind = len(l) - len(l.lstrip())
        if goal is not None:
            goal[2] += " " + s
            if s.endswith(" )"):
                goal[2] = goal[2][:-2].strip()
                toks.append(tuple(goal))
                goal = None
            continue
        m = re.match(r"^solve\( (.*) \)$", s)
        b = re.match(r"^by solve\( (.*) \)$", s)
        if m:
            toks.append(("solve", ind, m.group(1)))
        elif b:
            # a step whose every case is closed at once
            toks.append(("solve", ind, b.group(1)))
            toks.append(("qed", ind, ""))
        elif s.startswith("solve( "):
            goal = ["solve", ind, s[len("solve( "):]]
        elif s.startswith("case "):
            toks.append(("case", ind, s[5:].strip()))
        elif s in ("next", "qed"):
            toks.append((s, ind, ""))
        elif s.startswith("by ") or s == "SOLVED":
            toks.append(("leaf", ind, s))

    pos = 0

    def steps(ind):
        """The steps from `pos` on at indentation `ind`: a step's cases are at `ind + 2`, each
        followed by `next`, the last by `qed`, both at `ind`; a case's steps are at `ind + 2`."""
        nonlocal pos
        out = []
        while pos < len(toks):
            kind, i, arg = toks[pos]
            if kind == "solve" and i == ind:
                pos += 1
                st = Step(arg)
                out.append(st)
                while pos < len(toks) and toks[pos][0] == "case" and toks[pos][1] == ind + 2:
                    name = toks[pos][2]
                    pos += 1
                    st.cases.append((name, steps(ind + 2)))
                    if pos < len(toks) and toks[pos][0] == "next" and toks[pos][1] == ind:
                        pos += 1
                if pos < len(toks) and toks[pos][0] == "qed" and toks[pos][1] == ind:
                    pos += 1
                return out
            if kind == "leaf" and i == ind:
                pos += 1
                return out
            if i < ind or kind in ("next", "qed", "case"):
                return out
            pos += 1
        return out

    return steps(0)


def runs(text):
    """The messages of each `certify` run: in a test file, the docstring of each `#guard_msgs`
    that pins a run of `certify`, so that a run that printed no plan keeps its place; in other
    output, each message that prints a plan."""
    if "#guard_msgs" in text:
        pins = re.findall(r"^/--\n(.*?)^-/\n#guard_msgs\b", text, re.S | re.M)
        return [p for p in pins if "certify" in p]
    return ["the plan in Tamarin's proof syntax:\n" + b
            for b in re.split(r"the plan in Tamarin's proof syntax:\n", text)[1:]]


def parse_ours(text, index=0, lemma="plan"):
    """The plan the `index`-th run of `certify` prints, as a list of steps (simplifier steps left
    out); exits with a message where that run printed none."""
    rs = runs(text)
    if index >= len(rs):
        sys.exit(f"{lemma}: there is no run {index} of certify: the output has {len(rs)}")
    parts = re.split(r"the plan in Tamarin's proof syntax:\n", rs[index], maxsplit=1)
    if len(parts) < 2:
        first = next((l for l in rs[index].splitlines() if l.strip()), "")
        sys.exit(f"{lemma}: run {index} of certify printed no plan: {first}")
    block = parts[1]
    toks = []
    for l in block.splitlines():
        if not l.strip() or re.match(r"^(\S*(info|warning|error)\b|---|-/)", l):
            break
        ind = len(l) - len(l.lstrip())
        s = l.strip()
        if s.startswith("solve( "):
            toks.append(("solve", ind, s[len("solve( "):-2]))
        elif s.startswith("case "):
            parts = s.split(" ", 2)
            toks.append(("case", ind, parts[2] if len(parts) > 2 else ""))
        # bracketed simplifier steps and leaves are left out

    pos = 0

    def steps(ind):
        """A step at `ind` with several cases has them at `ind + 2`, their steps at `ind + 4`;
        a step with one case is followed by that case's steps at `ind`."""
        nonlocal pos
        out = []
        while pos < len(toks):
            kind, i, arg = toks[pos]
            if i < ind or kind == "case":
                return out
            if kind == "solve" and i == ind:
                pos += 1
                st = Step(arg)
                out.append(st)
                if pos < len(toks) and toks[pos][0] == "case" and toks[pos][1] == ind + 2:
                    while pos < len(toks) and toks[pos][0] == "case" and toks[pos][1] == ind + 2:
                        name = toks[pos][2]
                        pos += 1
                        st.cases.append((name, steps(ind + 4)))
                else:
                    st.cases.append(("", steps(ind)))
                return out
            pos += 1
        return out

    return steps(0)


# ---------------------------------------------------------------------------------------------
# The walk
# ---------------------------------------------------------------------------------------------

def rules_of(name):
    return set(r for r in re.sub(r"\bc_", "ku_", name).split("+") if r)


def pair_cases(tc, oc):
    """Pair Tamarin's cases with ours: by a rule they add, then the rest by position."""
    pairs, used = [], set()
    for tn, ts in tc:
        hit = next((k for k, (on, _) in enumerate(oc)
                    if k not in used and rules_of(tn) & rules_of(on)), None)
        if hit is not None:
            used.add(hit)
        pairs.append(((tn, ts), hit))
    rest = [k for k in range(len(oc)) if k not in used]
    out = []
    for t, hit in pairs:
        if hit is None and rest:
            hit = rest.pop(0)
        out.append((t, oc[hit] if hit is not None else None))
    out += [(None, oc[k]) for k in rest]
    return out


def earlier(goal, passed):
    """The plan solved this goal of Tamarin's earlier on the path: a goal of the same shape, not
    one of the kinds whose shape names no fact (a disjunction, a split, a chain)."""
    s = shape(goal)
    return s not in ("disjunction", "split", "chain") and s in passed


def later(goal, os_):
    """The plan solves this goal of Tamarin's later on the path: a step of `os_` or below one has
    a goal that agrees with it, not one of the kinds whose shape names no fact."""
    if shape(goal) in ("disjunction", "split", "chain"):
        return None
    g = shape_tree(goal, True)
    for o in os_:
        if agree(g, shape_tree(o.goal, True)):
            return o
        for _, sub in o.cases:
            hit = later(goal, sub)
            if hit is not None:
                return hit
    return None


def walk(ts, os_, depth, report, passed):
    pad = "  " * depth
    while ts or os_:
        if not ts:
            for o in os_:
                report.append(("+", f"{pad}+ plan only:    {o.goal}"))
            return
        if not os_:
            for t in ts:
                mark = "↕" if earlier(t.goal, passed) else "-"
                text = "solved earlier by the plan" if mark == "↕" else "Tamarin only"
                report.append((mark, f"{pad}{mark} {text}: {t.goal}"))
            return
        t, o = ts[0], os_[0]
        st, so = shape_tree(t.goal), shape_tree(o.goal)
        if agree(shape_tree(t.goal, True), shape_tree(o.goal, True)):
            mark = "=" if st == so else "≈"
            report.append((mark, f"{pad}{mark} {t.goal}"))
            if mark == "≈":
                report.append((None, f"{pad}  plan: {o.goal}"))
            for tcase, ocase in pair_cases(t.cases, o.cases):
                tname = tcase[0] if tcase else "—"
                oname = ocase[0] if ocase else "—"
                if len(t.cases) > 1 or len(o.cases) > 1:
                    report.append((None, f"{pad}  case {tname or '·'} / {oname or '·'}"))
                walk(tcase[1] if tcase else [], ocase[1] if ocase else [], depth + 2, report,
                     passed + [shape(o.goal)])
            return
        if len(o.cases) == 1:
            report.append(("+", f"{pad}+ plan only:    {o.goal}"))
            passed = passed + [shape(o.goal)]
            os_ = o.cases[0][1]
            continue
        if earlier(t.goal, passed):
            report.append(("↕", f"{pad}↕ solved earlier by the plan: {t.goal}"))
            ts = t.cases[0][1] if len(t.cases) == 1 else []
            continue
        hit = later(t.goal, os_)
        if hit is not None:
            # the plan has the goal, and takes another one first: the walk stops here
            report.append(("↕", f"{pad}↕ solved later by the plan: {t.goal}"))
            report.append((None, f"{pad}  plan first:  {o.goal}"))
            report.append((None, f"{pad}  plan later:  {hit.goal}"))
            return
        if len(t.cases) == 1:
            report.append(("-", f"{pad}- Tamarin only: {t.goal}"))
            ts = t.cases[0][1]
            continue
        if t.cases:
            # a step with several cases that the plan does not take: each of its cases is
            # compared with what the plan does from here
            report.append(("-", f"{pad}- Tamarin only: {t.goal}"))
            for name, sub in t.cases:
                report.append((None, f"{pad}  case {name} / (the plan, from here)"))
                walk(sub, os_, depth + 2, report, passed)
            return
        report.append(("≠", f"{pad}≠ Tamarin: {t.goal}"))
        report.append((None, f"{pad}  plan:    {o.goal}"))
        return


def where(report, k):
    """The lines of the report above its `k`-th on the way down to it: each nearest earlier line
    with less indentation (the steps and cases the walk went through), then the line itself and
    the plan's goals that follow it."""
    def indent(line):
        return len(line) - len(line.lstrip())
    path, ind = [], indent(report[k][1])
    for _, line in reversed(report[:k]):
        if indent(line) < ind:
            path.insert(0, line)
            ind = indent(line)
    path.append(report[k][1])
    for m, line in report[k + 1:]:
        if m is not None or not line.lstrip().startswith("plan"):
            break
        path.append(line)
    return path


def main():
    args = sys.argv[1:]
    check = "--check" in args
    args = [a for a in args if a != "--check"]
    tam = open(args[0]).read()
    lemma = args[1]
    ours = open(args[2]).read()
    index = int(args[3]) if len(args) > 3 else 0
    report = []
    walk(parse_tamarin(tam, lemma), parse_ours(ours, index, lemma), 0, report, [])
    for _, line in report:
        print(line)
    n = {k: sum(1 for m, _ in report if m == k) for k in ("=", "≈", "≠", "+", "-", "↕")}
    print(f"{lemma}: {n['=']} steps agree, {n['≈']} agree up to an instance, {n['↕']} in "
          f"another order, {n['+']} plan only, {n['-']} Tamarin only, {n['≠']} differ")
    if check:
        bad = [k for k, (m, _) in enumerate(report) if m in ("≠", "↕")]
        for k in bad:
            kind = ("the two take different goals" if report[k][0] == "≠"
                    else "the plan solves Tamarin's goal in another order")
            print(f"{lemma}: the plan leaves Tamarin's proof: {kind}, at", file=sys.stderr)
            for line in where(report, k):
                print(f"    {line}", file=sys.stderr)
        if bad:
            sys.exit(1)


if __name__ == "__main__":
    main()
