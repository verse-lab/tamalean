import TamaleanDHExample.Sources
import TamaleanCore.AtomicSources
import TamaleanCore.RTheoryFresh

/-!
# The signed-DH deconstruction kernel (over the FRAGMENT)

Like `Sources.lean`, this file is stated against `ModelComm.lean` — the
exponent-commutation fragment — not against `Model.lean`, which selects Tamarin's full DH
theory.  See the header of `Sources.lean` for why the one-step `KU` source analysis does
not survive collapse rules.

`DerivedSources` proves output anchoring — "every reachable `KD(c)` is
extractable from an earlier reachable `Out(o)`" — only for a registry whose
theory is structural at constructors, because its proof turns `evalT` into `eval`
everywhere (`kd_extractable_of_out_gated`, `DerivedSources.lean`).  The DH registry
genuinely normalizes, so none of that layer
applies here and the anchoring argument has to be redone theory-aware.

Redoing it is cheap for *this* model for one reason: every destructor carrier
is headed by `sign` or `format`, and the registry's carrier — the exponent-commutation
base with the model's own `equations:` layered on top — is argument-wise at every
**opaque** head, i.e. away from `exp` and away from the six destructor heads
(`Sources.norm_argwise`).  So a normalized carrier is the constructor applied to
normalized arguments, and one deconstruction step still reads off one argument.  `ExtractionPath` below is therefore stated directly on
normalized terms, with one constructor per registered axiom, and the anchoring
lemma is proved by the same strong induction on trace position.

What the model's six axioms do *not* have is a key premise: `extract/1` and
`ex1..ex5/1` are unary, so `kdApply` adds no `KU` obligation.  Consequently the
extraction relation carries no side conditions at all, and everything that
bounds the attacker's deconstruction of this protocol comes from the shape of
the five reachable `Out` terms.
-/

namespace TamaleanDHExample.Agreement

open TamaleanCore TamaleanCore.DerivedSources TamaleanDHExample.DHComm
open TamaleanDHExample.Sources

private abbrev Term := protocolSig.GTerm

/-! ## Term shorthands -/

/-- A signature `sign(m, k)`. -/
def signT (m k : Term) : Term := .func Fun.sign [m, k]

/-- A five-field wire message. -/
def formatT (a₁ a₂ a₃ a₄ a₅ : Term) : Term := .func Fun.format [a₁, a₂, a₃, a₄, a₅]

/-- An exponentiation `b^e`. -/
def expT (b e : Term) : Term := .func Fun.exp [b, e]

/-- A public key `pk(s)`. -/
def pkT (s : Term) : Term := .func Fun.pk [s]

/-- The generator constant `'g'`. -/
def gT : Term := .const "g"

/-! ## Normalization is argument-wise on this model's constructors -/

/-- The DH registry's term normalizer, named.  It is **not** `DH.dhNorm` any more: the
model's own `equations:` are folded into the carrier, so the normalizer is the combined
one — exponent commutation with the six destructor rules layered on top. -/
theorem normTerm_eq (t : Term) :
    registry.theory.normTerm t = rtheory.rNorm t := rfl

/-- **Tripwire, replacing the old local `norm_func`.**  Normalization is argument-wise at
an **opaque** head — one that is neither `exp` (where the AC base merges exponents) nor one
of the six destructor heads (where the destructor layer projects).  This is exactly
`Sources.norm_argwise`; the former side condition `f ≠ .exp` no longer suffices, because
`norm (extract (sign m k)) = m` is not `extract` applied to normalized arguments. -/
example {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    registry.theory.normTerm (.func f args) =
      .func f (args.map registry.theory.normTerm) :=
  norm_argwise hf args

/-- Normalization of a signature is argument-wise. -/
theorem norm_sign (m k : Term) :
    registry.theory.normTerm (signT m k) =
      signT (registry.theory.normTerm m) (registry.theory.normTerm k) := by
  simpa [signT] using norm_argwise (f := Fun.sign) (by decide) [m, k]

/-- Normalization of a wire message is field-wise. -/
theorem norm_format (a₁ a₂ a₃ a₄ a₅ : Term) :
    registry.theory.normTerm (formatT a₁ a₂ a₃ a₄ a₅) =
      formatT (registry.theory.normTerm a₁) (registry.theory.normTerm a₂)
        (registry.theory.normTerm a₃) (registry.theory.normTerm a₄)
        (registry.theory.normTerm a₅) := by
  simpa [formatT] using norm_argwise (f := Fun.format) (by decide) [a₁, a₂, a₃, a₄, a₅]

/-- Normalization of a public key is argument-wise. -/
theorem norm_pk (s : Term) :
    registry.theory.normTerm (pkT s) = pkT (registry.theory.normTerm s) := by
  simpa [pkT] using norm_argwise (f := Fun.pk) (by decide) [s]

/-! ## Extraction paths -/

/-- `ExtractionPath result carrier`: the attacker reaches `result` from the
normalized `carrier` by a chain of this model's six destructors.  `extract`
takes the payload of a signature; `exᵢ` takes the `i`-th field of a wire
message.  No constructor records an obligation: all six axioms are unary, so
`kdApply` needs no key. -/
inductive ExtractionPath : Term → Term → Prop where
  | refl (t : Term) : ExtractionPath t t
  | extract {m k o : Term} :
      ExtractionPath (signT m k) o → ExtractionPath m o
  | ex1 {a₁ a₂ a₃ a₄ a₅ o : Term} :
      ExtractionPath (formatT a₁ a₂ a₃ a₄ a₅) o → ExtractionPath a₁ o
  | ex2 {a₁ a₂ a₃ a₄ a₅ o : Term} :
      ExtractionPath (formatT a₁ a₂ a₃ a₄ a₅) o → ExtractionPath a₂ o
  | ex3 {a₁ a₂ a₃ a₄ a₅ o : Term} :
      ExtractionPath (formatT a₁ a₂ a₃ a₄ a₅) o → ExtractionPath a₃ o
  | ex4 {a₁ a₂ a₃ a₄ a₅ o : Term} :
      ExtractionPath (formatT a₁ a₂ a₃ a₄ a₅) o → ExtractionPath a₄ o
  | ex5 {a₁ a₂ a₃ a₄ a₅ o : Term} :
      ExtractionPath (formatT a₁ a₂ a₃ a₄ a₅) o → ExtractionPath a₅ o

namespace ExtractionPath

/-- Any predicate closed under the six destructor steps and holding of the
carrier holds of everything extractable from it. -/
theorem holds_of_closed {P : Term → Prop} {result carrier : Term}
    (path : ExtractionPath result carrier)
    (hsign : ∀ m k, P (signT m k) → P m)
    (h₁ : ∀ a₁ a₂ a₃ a₄ a₅, P (formatT a₁ a₂ a₃ a₄ a₅) → P a₁)
    (h₂ : ∀ a₁ a₂ a₃ a₄ a₅, P (formatT a₁ a₂ a₃ a₄ a₅) → P a₂)
    (h₃ : ∀ a₁ a₂ a₃ a₄ a₅, P (formatT a₁ a₂ a₃ a₄ a₅) → P a₃)
    (h₄ : ∀ a₁ a₂ a₃ a₄ a₅, P (formatT a₁ a₂ a₃ a₄ a₅) → P a₄)
    (h₅ : ∀ a₁ a₂ a₃ a₄ a₅, P (formatT a₁ a₂ a₃ a₄ a₅) → P a₅)
    (hcarrier : P carrier) : P result := by
  induction path with
  | refl _ => exact hcarrier
  | extract _ ih => exact hsign _ _ (ih hcarrier)
  | ex1 _ ih => exact h₁ _ _ _ _ _ (ih hcarrier)
  | ex2 _ ih => exact h₂ _ _ _ _ _ (ih hcarrier)
  | ex3 _ ih => exact h₃ _ _ _ _ _ (ih hcarrier)
  | ex4 _ ih => exact h₄ _ _ _ _ _ (ih hcarrier)
  | ex5 _ ih => exact h₅ _ _ _ _ _ (ih hcarrier)

/-- Composition: extraction paths compose along their shared midpoint. -/
theorem trans {u m o : Term} (h₁ : ExtractionPath u m) (h₂ : ExtractionPath m o) :
    ExtractionPath u o := by
  induction h₁ with
  | refl _ => exact h₂
  | extract _ ih => exact .extract (ih h₂)
  | ex1 _ ih => exact .ex1 (ih h₂)
  | ex2 _ ih => exact .ex2 (ih h₂)
  | ex3 _ ih => exact .ex3 (ih h₂)
  | ex4 _ ih => exact .ex4 (ih h₂)
  | ex5 _ ih => exact .ex5 (ih h₂)

/-- A term a destructor can act on: only these two shapes have a carrier. -/
def Peelable (t : Term) : Prop :=
  (∃ m k, t = signT m k) ∨ ∃ a₁ a₂ a₃ a₄ a₅, t = formatT a₁ a₂ a₃ a₄ a₅

/-- Nothing is extractable from an unpeelable carrier but the carrier itself. -/
theorem eq_of_not_peelable {result carrier : Term}
    (path : ExtractionPath result carrier) (h : ¬ Peelable carrier) :
    result = carrier := by
  induction path with
  | refl _ => rfl
  | extract _ ih => exact absurd (.inl ⟨_, _, (ih h).symm⟩) h
  | ex1 _ ih => exact absurd (.inr ⟨_, _, _, _, _, (ih h).symm⟩) h
  | ex2 _ ih => exact absurd (.inr ⟨_, _, _, _, _, (ih h).symm⟩) h
  | ex3 _ ih => exact absurd (.inr ⟨_, _, _, _, _, (ih h).symm⟩) h
  | ex4 _ ih => exact absurd (.inr ⟨_, _, _, _, _, (ih h).symm⟩) h
  | ex5 _ ih => exact absurd (.inr ⟨_, _, _, _, _, (ih h).symm⟩) h

/-- A fresh atom has no destructor carrier. -/
theorem not_peelable_fresh (n : Nat) : ¬ Peelable (.fresh n) := by
  rintro (⟨m, k, h⟩ | ⟨_, _, _, _, _, h⟩) <;> simp [signT, formatT] at h

/-- A public name has no destructor carrier. -/
theorem not_peelable_const (c : String) : ¬ Peelable (.const c) := by
  rintro (⟨m, k, h⟩ | ⟨_, _, _, _, _, h⟩) <;> simp [signT, formatT] at h

/-- A DH share has no destructor carrier: no axiom destructs `exp`. -/
theorem not_peelable_exp (b e : Term) : ¬ Peelable (expT b e) := by
  rintro (⟨m, k, h⟩ | ⟨_, _, _, _, _, h⟩) <;> simp [signT, formatT, expT] at h

/-- A public key has no destructor carrier. -/
theorem not_peelable_pk (s : Term) : ¬ Peelable (pkT s) := by
  rintro (⟨m, k, h⟩ | ⟨_, _, _, _, _, h⟩) <;> simp [signT, formatT, pkT] at h

end ExtractionPath

/-- One destructor child: what a single deconstruction step of `parent`
exposes. -/
def Child (parent child : Term) : Prop :=
  (∃ k, parent = signT child k) ∨
  (∃ a₂ a₃ a₄ a₅, parent = formatT child a₂ a₃ a₄ a₅) ∨
  (∃ a₁ a₃ a₄ a₅, parent = formatT a₁ child a₃ a₄ a₅) ∨
  (∃ a₁ a₂ a₄ a₅, parent = formatT a₁ a₂ child a₄ a₅) ∨
  (∃ a₁ a₂ a₃ a₅, parent = formatT a₁ a₂ a₃ child a₅) ∨
  ∃ a₁ a₂ a₃ a₄, parent = formatT a₁ a₂ a₃ a₄ child

namespace ExtractionPath

/-- **Peel the chain from the carrier end.**  Either nothing was extracted, or
a first destructor step leaves the carrier and the rest continues from the
child.  This is the form the source analysis wants: it case-splits on what the
attacker can do to a *known* term. -/
theorem head_cases {u o : Term} (path : ExtractionPath u o) :
    u = o ∨ ∃ mid, Child o mid ∧ ExtractionPath u mid := by
  induction path with
  | refl _ => exact .inl rfl
  | @extract m k o _ ih =>
      rcases ih with h | ⟨mid, hc, hch⟩
      · exact .inr ⟨m, h ▸ .inl ⟨k, rfl⟩, .refl m⟩
      · exact .inr ⟨mid, hc, .extract hch⟩
  | @ex1 a₁ a₂ a₃ a₄ a₅ o _ ih =>
      rcases ih with h | ⟨mid, hc, hch⟩
      · exact .inr ⟨a₁, h ▸ .inr (.inl ⟨a₂, a₃, a₄, a₅, rfl⟩), .refl a₁⟩
      · exact .inr ⟨mid, hc, .ex1 hch⟩
  | @ex2 a₁ a₂ a₃ a₄ a₅ o _ ih =>
      rcases ih with h | ⟨mid, hc, hch⟩
      · exact .inr ⟨a₂, h ▸ .inr (.inr (.inl ⟨a₁, a₃, a₄, a₅, rfl⟩)), .refl a₂⟩
      · exact .inr ⟨mid, hc, .ex2 hch⟩
  | @ex3 a₁ a₂ a₃ a₄ a₅ o _ ih =>
      rcases ih with h | ⟨mid, hc, hch⟩
      · exact .inr ⟨a₃, h ▸ .inr (.inr (.inr (.inl ⟨a₁, a₂, a₄, a₅, rfl⟩))),
          .refl a₃⟩
      · exact .inr ⟨mid, hc, .ex3 hch⟩
  | @ex4 a₁ a₂ a₃ a₄ a₅ o _ ih =>
      rcases ih with h | ⟨mid, hc, hch⟩
      · exact .inr ⟨a₄,
          h ▸ .inr (.inr (.inr (.inr (.inl ⟨a₁, a₂, a₃, a₅, rfl⟩)))), .refl a₄⟩
      · exact .inr ⟨mid, hc, .ex4 hch⟩
  | @ex5 a₁ a₂ a₃ a₄ a₅ o _ ih =>
      rcases ih with h | ⟨mid, hc, hch⟩
      · exact .inr ⟨a₅,
          h ▸ .inr (.inr (.inr (.inr (.inr ⟨a₁, a₂, a₃, a₄, rfl⟩)))), .refl a₅⟩
      · exact .inr ⟨mid, hc, .ex5 hch⟩

/-- Constants are unpeelable, in the form the field analysis needs. -/
theorem not_peelable_of_isConst {t : Term} (h : t.IsConst) : ¬ Peelable t := by
  cases t with
  | fresh n => exact not_peelable_fresh n
  | const c => exact not_peelable_const c
  | func f args => exact absurd h (by simp [GTerm.IsConst])

/-- **What an honest signed wire message exposes.**  Everything the attacker can
deconstruct out of it is the message, its payload, its tag, its trailing DH
share, or something reachable from one of the three remaining fields. -/
theorem honest_out_cases {tag b a x e k u : Term} (hntag : ¬ Peelable tag)
    (path : ExtractionPath u (signT (formatT tag b a x (expT gT e)) k)) :
    u = signT (formatT tag b a x (expT gT e)) k ∨
    u = formatT tag b a x (expT gT e) ∨ u = tag ∨
    ExtractionPath u b ∨ ExtractionPath u a ∨ ExtractionPath u x ∨
    u = expT gT e := by
  refine path.holds_of_closed
    (P := fun t => t = signT (formatT tag b a x (expT gT e)) k ∨
      t = formatT tag b a x (expT gT e) ∨ t = tag ∨
      ExtractionPath t b ∨ ExtractionPath t a ∨ ExtractionPath t x ∨
      t = expT gT e) ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl)
  · intro m k' h
    rcases h with h | h | h | h | h | h | h
    · simp only [signT, GTerm.func.injEq, List.cons.injEq, and_true,
        true_and] at h
      exact .inr (.inl h.1)
    · exact absurd h (by simp [signT, formatT])
    · exact absurd (Or.inl ⟨m, k', h.symm⟩ : Peelable tag) hntag
    · exact .inr (.inr (.inr (.inl (.extract h))))
    · exact .inr (.inr (.inr (.inr (.inl (.extract h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.extract h))))))
    · exact absurd h (by simp [signT, expT])
  all_goals (
    intro c₁ c₂ c₃ c₄ c₅ h
    rcases h with h | h | h | h | h | h | h
    · exact absurd h (by simp [signT, formatT])
    · simp only [formatT, GTerm.func.injEq, List.cons.injEq, and_true,
        true_and] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1; subst h2; subst h3; subst h4; subst h5
      first
        | exact .inr (.inr (.inl rfl))
        | exact .inr (.inr (.inr (.inl (.refl _))))
        | exact .inr (.inr (.inr (.inr (.inl (.refl _)))))
        | exact .inr (.inr (.inr (.inr (.inr (.inl (.refl _))))))
        | exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
    · exact absurd (Or.inr ⟨c₁, c₂, c₃, c₄, c₅, h.symm⟩ : Peelable tag) hntag
    · exact .inr (.inr (.inr (.inl (by
        first
          | exact .ex1 h | exact .ex2 h | exact .ex3 h | exact .ex4 h
          | exact .ex5 h))))
    · exact .inr (.inr (.inr (.inr (.inl (by
        first
          | exact .ex1 h | exact .ex2 h | exact .ex3 h | exact .ex4 h
          | exact .ex5 h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (by
        first
          | exact .ex1 h | exact .ex2 h | exact .ex3 h | exact .ex4 h
          | exact .ex5 h))))))
    · exact absurd h (by simp [formatT, expT]))

end ExtractionPath

/-- Facts in a reachable state are normalized. -/
theorem normFact_of_mem {dt : GDetailedTrace protocolSig} {i : Nat}
    {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {f : GFact protocolSig} (hf : f ∈ state) :
    registry.theory.normFact f = f := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  rcases hf with hlinear | hpersistent
  · exact hstateNorm.1 _ hlinear
  · exact hstateNorm.2 _ hpersistent

/-- Terms carried by a reachable fact are normalized. -/
theorem normTerm_of_mem_In {dt : GDetailedTrace protocolSig} {i : Nat}
    {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Term} (hf : GFact.In t ∈ state) :
    registry.theory.normTerm t = t := by
  have h := normFact_of_mem hpre hf
  simpa [registry.theory.normFact_eq, GFact.mapTerms] using h

/-- The term carried by a reachable `Out` fact is normalized. -/
theorem normTerm_of_mem_Out {dt : GDetailedTrace protocolSig} {i : Nat}
    {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Term} (hf : GFact.Out t ∈ state) :
    registry.theory.normTerm t = t := by
  have h := normFact_of_mem hpre hf
  simpa [registry.theory.normFact_eq, GFact.mapTerms] using h

/-! ## Reachability with the state's own fact

`ReachableFactBefore` normalizes the fact it is handed.  Every fact this file
transports *out* of a state is already the state's own, hence normalized
(`normFact_of_mem`), and keeping it un-normalized is what lets an extraction
path be threaded through it.  `ReachableRaw` is that variant; `toBefore`
converts back at the interface. -/

/-- A fact that literally occurs in a reachable prefix state below `b`. -/
def ReachableRaw (dt : GDetailedTrace protocolSig) (b : Nat)
    (f : GFact protocolSig) : Prop :=
  ∃ j, j < b ∧ ∃ s, GSteps registry initialState (dt.take j) s ∧ f ∈ s

/-- A state's own fact is normalized, so raw reachability is reachability. -/
theorem ReachableRaw.toBefore {dt : GDetailedTrace protocolSig} {b : Nat}
    {f : GFact protocolSig} (h : ReachableRaw dt b f) :
    ReachableFactBefore registry dt b f := by
  obtain ⟨j, hj, s, hpres, hmem⟩ := h
  exact ⟨j, hj, s, hpres, by rw [normFact_of_mem hpres hmem]; exact hmem⟩

/-- Raw reachability is monotone in the bound. -/
theorem ReachableRaw.mono {dt : GDetailedTrace protocolSig} {b b' : Nat}
    (hb : b ≤ b') {f : GFact protocolSig} (h : ReachableRaw dt b f) :
    ReachableRaw dt b' f := by
  obtain ⟨j, hj, rest⟩ := h
  exact ⟨j, Nat.lt_of_lt_of_le hj hb, rest⟩

/-! ## Output anchoring, theory-aware -/

/-- The axiom list, with the carrier of each destructor read off. -/
private theorem axiom_carrier {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) :
    (ax.rule.args.filter (ax.rule.rhs.occursIn ·) =
        [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]] ∧
      ax.rule.rhs = .metaVar ⟨0⟩) ∨
    ∃ j : Fin 5,
      ax.rule.args.filter (ax.rule.rhs.occursIn ·) =
          [.func Fun.format [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
            .metaVar ⟨3⟩, .metaVar ⟨4⟩]] ∧
        ax.rule.rhs = .metaVar ⟨j.val⟩ := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨⟨0, by decide⟩, rfl, rfl⟩
  · exact .inr ⟨⟨1, by decide⟩, rfl, rfl⟩
  · exact .inr ⟨⟨2, by decide⟩, rfl, rfl⟩
  · exact .inr ⟨⟨3, by decide⟩, rfl, rfl⟩
  · exact .inr ⟨⟨4, by decide⟩, rfl, rfl⟩

/-- A theory-deconstruction step of this registry concludes an exponentiation: its
symbol is `exp` (the builtin's only symbol), and the carrier keeps the head and arity of a
non-destructor application (`shapeSafe_of_nonDestructor`). -/
theorem kdTheory_conclusion_exp {f : Fun} (hf : f ∈ builtinSymbols) (as : List Term)
    (hlen : as.length = protocolSig.funArity f) :
    ∃ b e, registry.theory.normTerm (.func f as) = expT b e := by
  simp only [builtinSymbols, List.mem_singleton] at hf
  subst hf
  have hsh := norm_shape (shapeSafe_of_nonDestructor (g := Fun.exp) rfl) as
  rw [hlen, show protocolSig.funArity Fun.exp = 2 from rfl] at hsh
  generalize registry.theory.normTerm (.func Fun.exp as) = t at hsh ⊢
  match t, hsh with
  | .func g [b, e], hsh =>
      have hg : g = Fun.exp := by simpa [Spine.topShape] using hsh
      exact ⟨b, e, by rw [hg]; rfl⟩
  | .func _ [], hsh => simp [Spine.topShape] at hsh
  | .func _ [_], hsh => simp [Spine.topShape] at hsh
  | .func _ (_ :: _ :: _ :: _), hsh => simp [Spine.topShape] at hsh
  | .fresh _, hsh => simp [Spine.topShape] at hsh
  | .const _, hsh => simp [Spine.topShape] at hsh

/-- **The DH anchoring lemma.**  Whenever `KD(c)` is reachable, either some `Out(o)` is
reachable strictly earlier and `c` is extractable from `o`, or `c` is an exponentiation.

This is `DerivedSources.kd_extractable_of_out` redone for a normalizing theory:
`irecv` gives `o = c`, and a `kdApply` step prepends one destructor to the chain
that, by induction on trace position, already reaches its carrier.  The step
that the syntactic proof gets for free — the carrier's normal form is the
constructor applied to normalized arguments — is `norm_sign`/`norm_format`.

The second disjunct is the attacker's theory deconstruction (`d_exp`, Tamarin's rule of
the same name): from `KD(x)` and `KU(y)` it has `KD(x^y)`, which no output need contain.
It is harmless for every use below — an exponentiation is not `Peelable`, so no destructor
takes it apart, and no signature or wire message is one. -/
theorem kd_anchored {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState protocolSig},
      GSteps registry initialState (dt.take i) s →
      ∀ {c : Term}, GFact.KD c ∈ s →
        (∃ o, ReachableRaw dt i (GFact.Out o) ∧ ExtractionPath c o) ∨
          ∃ b e, c = expT b e := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro s hpre c hc
    obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hc
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have htheory : (dt[p]'hp).theory = registry.theory :=
      registry.step_theory ⟨_final, hsteps⟩ hp
    rcases kd_producer_classification_with registry_standard hrule hconcl with
        hirecv | ⟨rho, hkd, hcarrier1, _id, _hrhs⟩ | ⟨f, hf, _hnd, idx, hidx, hkdt⟩
    rotate_left 2
    · -- `d_exp`: the conclusion is an exponentiation
      right
      rw [GStep.conclusion, hkdt] at hconcl
      simp only [AttackerRules.kdTheoryRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, GFact.KD.injEq, GTermPattern.eval_func, List.map_map,
        Function.comp_def, GTermPattern.eval_metaVar, htheory] at hconcl
      obtain ⟨b, e, h⟩ := kdTheory_conclusion_exp hf
        ((List.range (protocolSig.funArity f)).map fun n => (dt[p]'hp).valuation ⟨n⟩)
        (by simp)
      exact ⟨b, e, hconcl.trans h⟩
    · -- `irecv`: the output itself
      have hval : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = c := by
        rw [GStep.conclusion, hirecv] at hconcl
        have heq : c = registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
          simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
            GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
            GFactPattern.eval, htheory] using hconcl
        exact heq.symm
      have hOutPrem : GFact.Out c ∈ (dt[p]'hp).premise := by
        rw [GStep.mem_premise]
        refine ⟨.Out AttackerRules.x, ?_, ?_⟩
        · rw [hirecv]; simp [AttackerRules.irecv]
        · simp only [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
            GFact.mapTerms, GFactPattern.eval, AttackerRules.x,
            AttackerRules.x_id, GTermPattern.eval_metaVar]
          rw [hval]
      exact .inl ⟨c, ⟨p, hpi, state0, hpre0, htrans.premise_avail _ hOutPrem⟩, .refl c⟩
    · -- `kdApply ρ`: prepend one destructor step
      obtain ⟨carrier, hfilter⟩ :
          ∃ a, rho.args.filter (rho.rhs.occursIn ·) = [a] := by
        rcases hh : rho.args.filter (rho.rhs.occursIn ·) with _ | ⟨a, _ | _⟩
        · rw [hh] at hcarrier1; simp at hcarrier1
        · exact ⟨a, rfl⟩
        · rw [hh] at hcarrier1; simp at hcarrier1
      have hcin : carrier ∈ rho.args ∧ rho.rhs.occursIn carrier = true := by
        have hm : carrier ∈ rho.args.filter (rho.rhs.occursIn ·) := by
          rw [hfilter]; simp
        simpa [List.mem_filter] using hm
      have hc_eq : c = registry.theory.normTerm
          (rho.rhs.eval (dt[p]'hp).valuation) := by
        rw [GStep.conclusion, hkd] at hconcl
        simpa [AttackerRules.kdApplyRule, GFactPattern.evalT, htheory,
          registry.theory.normFact_eq, GFact.mapTerms, GFactPattern.eval]
          using hconcl
      have hKDcarrier : GFact.KD (registry.theory.normTerm
          (carrier.eval (dt[p]'hp).valuation)) ∈ state0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise, hkd]
        refine ⟨.KD carrier, ?_, ?_⟩
        · simp only [AttackerRules.kdApplyRule, List.mem_map]
          exact ⟨carrier, hcin.1, by rw [if_pos hcin.2]⟩
        · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
            GFact.mapTerms, GFactPattern.eval]
      -- identify which axiom fired, hence the carrier's shape
      have hstep : ExtractStep registry (carrier.eval (dt[p]'hp).valuation)
          (rho.rhs.eval (dt[p]'hp).valuation) :=
        ⟨rho, carrier, (dt[p]'hp).valuation,
          ⟨(dt[p]'hp).lawfulRule, hrule, hkd⟩, hfilter, rfl, rfl⟩
      obtain ⟨ax, haxmem, carrier', tv', hfilter', hpar, hchi⟩ :=
        ExtractStep.axiom_inversion (axioms := axioms) (ps := protocolRules)
          rfl (by decide) hstep
      rcases axiom_carrier haxmem with ⟨hfc, hrhs⟩ | ⟨j, hfc, hrhs⟩
      · rw [hfc] at hfilter'
        have hcarrier' : carrier' = .func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩] := by
          simpa using hfilter'.symm
        rw [hcarrier'] at hpar
        rw [hrhs] at hchi
        have hparN : registry.theory.normTerm
            (carrier.eval (dt[p]'hp).valuation) =
              signT (registry.theory.normTerm (tv' ⟨0⟩))
                (registry.theory.normTerm (tv' ⟨1⟩)) := by
          rw [hpar]
          simpa [signT] using norm_sign (tv' ⟨0⟩) (tv' ⟨1⟩)
        rw [hparN] at hKDcarrier
        obtain ⟨o, hOut, hchain⟩ | ⟨b, e, hbe⟩ := ih p hpi hpre0 hKDcarrier
        rotate_left
        · exact absurd hbe (by simp [signT, expT])
        refine .inl ⟨o, ?_, ?_⟩
        · obtain ⟨q, hq, hrest⟩ := hOut
          exact ⟨q, Nat.lt_trans hq hpi, hrest⟩
        · have hcv : c = registry.theory.normTerm (tv' ⟨0⟩) := by
            rw [hc_eq, hchi]; rfl
          rw [hcv]
          exact .extract hchain
      · rw [hfc] at hfilter'
        have hcarrier' : carrier' = .func .format
            [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
              .metaVar ⟨4⟩] := by
          simpa using hfilter'.symm
        rw [hcarrier'] at hpar
        rw [hrhs] at hchi
        have hparN : registry.theory.normTerm
            (carrier.eval (dt[p]'hp).valuation) =
              formatT (registry.theory.normTerm (tv' ⟨0⟩))
                (registry.theory.normTerm (tv' ⟨1⟩))
                (registry.theory.normTerm (tv' ⟨2⟩))
                (registry.theory.normTerm (tv' ⟨3⟩))
                (registry.theory.normTerm (tv' ⟨4⟩)) := by
          rw [hpar]
          simpa [formatT] using
            norm_format (tv' ⟨0⟩) (tv' ⟨1⟩) (tv' ⟨2⟩) (tv' ⟨3⟩) (tv' ⟨4⟩)
        rw [hparN] at hKDcarrier
        obtain ⟨o, hOut, hchain⟩ | ⟨b, e, hbe⟩ := ih p hpi hpre0 hKDcarrier
        rotate_left
        · exact absurd hbe (by simp [formatT, expT])
        have hbound : ReachableRaw dt i (GFact.Out o) := by
          obtain ⟨q, hq, hrest⟩ := hOut
          exact ⟨q, Nat.lt_trans hq hpi, hrest⟩
        have hcv : c = registry.theory.normTerm (tv' ⟨j.val⟩) := by
          rw [hc_eq, hchi]; rfl
        rw [hcv]
        refine .inl ⟨o, hbound, ?_⟩
        match j with
        | ⟨0, _⟩ => exact .ex1 hchain
        | ⟨1, _⟩ => exact .ex2 hchain
        | ⟨2, _⟩ => exact .ex3 hchain
        | ⟨3, _⟩ => exact .ex4 hchain
        | ⟨4, _⟩ => exact .ex5 hchain

/-! ## Producer identification

Each query below has a decidable single-rule (or five-rule) source set, so the
producer is pinned by `Sources.producer` on `rawSources` rather than by a
hand-written registry scan. -/

/-- **Network input is attacker knowledge.**  `isend` is the only producer of an
`In` fact, and it consumes construction knowledge of the very same message. -/
theorem in_ku {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Term} (hIn : GFact.In t ∈ state) :
    ReachableRaw dt i (GFact.KU t) := by
  have hnorm : registry.theory.normTerm t = t := normTerm_of_mem_In hpre hIn
  have hmem : (GFactPattern.In (.metaVar ⟨0⟩)).evalT registry.theory
      (fun _ => t) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, hnorm] using hIn
  obtain ⟨p, hp, hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.In (.metaVar ⟨0⟩))).producer htr hpre hmem
  have hrules : (registry.rawSources
      (GFactPattern.In (Sig := protocolSig) (.metaVar ⟨0⟩))).rules =
      [AttackerRules.isend protocolSig] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  -- the message is the step's parameter
  have hval : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = t := by
    rw [GStep.conclusion, hrule] at hconcl
    have heq : registry.theory.normTerm t =
        registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
      simpa [AttackerRules.isend, AttackerRules.x, AttackerRules.x_id,
        GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, htheory] using hconcl
    rw [← heq, hnorm]
  have hKUPrem : GFact.KU t ∈ (dt[p]'hp).premise := by
    rw [GStep.mem_premise]
    refine ⟨.KU AttackerRules.x, ?_, ?_⟩
    · rw [hrule]; simp [AttackerRules.isend]
    · simp only [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval, AttackerRules.x,
        AttackerRules.x_id, GTermPattern.eval_metaVar]
      rw [hval]
  exact ⟨p, hpi, s0, hpre0, hprem _ hKUPrem⟩

/-- A term valuation given by a list of values. -/
private def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- **Long-term key registration pins its owner.**  `Register_key` is the only
producer of a `!Sk` fact and its side conditions make the owner a public name
and the key a fresh atom. -/
theorem sk_const_fresh {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a s : Term} (h : GFact.ProtoFact Fact.Sk [a, s] ∈ state) :
    a.IsConst ∧ s.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hna, hns⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Sk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory (valOf [a, s]) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, valOf, hna, hns] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
    GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
    GFactPattern.eval, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true,
      true_and] at hSk
    obtain ⟨hav, hsv⟩ := hSk
    refine ⟨?_, ?_⟩
    · have hc := hside (GTermCondition.isConst (.metaVar ⟨1⟩)) (by
        rw [hrule]; simp [Register_key, Register_keyRule])
      simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hc
      rw [← hav] at hc
      simpa [valOf, hna] using hc
    · have hf := hside (GTermCondition.isFresh (.metaVar ⟨0⟩)) (by
        rw [hrule]; simp [Register_key, Register_keyRule])
      simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hf
      rw [← hsv] at hf
      simpa [valOf, hns] using hf
  · exact absurd hPubk (by simp)
  · exact absurd hOut (by simp)

/-- **Public-key registration pins its owner** — the `!Pubk` half of the same
`Register_key` side conditions. -/
theorem pubk_const {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a q : Term} (h : GFact.ProtoFact Fact.Pubk [a, q] ∈ state) : a.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hna, hnq⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory
        (valOf [a, q]) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, valOf, hna, hnq] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
    GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
    GFactPattern.eval, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · exact absurd hSk (by simp)
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true,
      true_and] at hPubk
    have hc := hside (GTermCondition.isConst (.metaVar ⟨1⟩)) (by
      rw [hrule]; simp [Register_key, Register_keyRule])
    simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hc
    rw [← hPubk.1] at hc
    simpa [valOf, hna] using hc
  · exact absurd hOut (by simp)

/-- **Both endpoint names in a responder session are public names.**  `Bob_init`
is the only producer of `Setup_Bob`, and it reads them off registered keys. -/
theorem setupBob_const {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r b a kb ka : Term}
    (h : GFact.ProtoFact Fact.Setup_Bob [r, b, a, kb, ka] ∈ state) :
    b.IsConst ∧ a.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hnb, hna, hnkb, hnka⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩]).evalT registry.theory
        (valOf [r, b, a, kb, ka]) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, valOf, hnr, hnb, hna, hnkb, hnka] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩])).rules = [Bob_init] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Bob_init, Bob_initRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
    GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
    GFactPattern.eval, GTermPattern.eval_metaVar,
    GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hconcl
  obtain ⟨_, hbv, hav, _, _⟩ := hconcl
  have hSkPrem : GFact.ProtoFact Fact.Sk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
       registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩)] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval]
  have hPubkPrem : GFact.ProtoFact Fact.Pubk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩),
       registry.theory.normTerm (pkT ((dt[p]'hp).valuation ⟨4⟩))] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval, pkT]
  refine ⟨?_, ?_⟩
  · have := (sk_const_fresh htr hpre0 hSkPrem).1
    rw [← hbv] at this
    simpa [valOf, hnb] using this
  · have := pubk_const htr hpre0 hPubkPrem
    rw [← hav] at this
    simpa [valOf, hna] using this

/-- The initiator's mirror of `setupBob_const`. -/
theorem setupAlice_const {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb : Term}
    (h : GFact.ProtoFact Fact.Setup_Alice [r, a, b, ka, kb] ∈ state) :
    a.IsConst ∧ b.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hna, hnb, hnka, hnkb⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩]).evalT registry.theory
        (valOf [r, a, b, ka, kb]) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, valOf, hnr, hna, hnb, hnka, hnkb] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩])).rules = [Alice_init] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Alice_init, Alice_initRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
    GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
    GFactPattern.eval, GTermPattern.eval_metaVar,
    GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hconcl
  obtain ⟨_, hav, hbv, _, _⟩ := hconcl
  have hSkPrem : GFact.ProtoFact Fact.Sk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
       registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩)] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], ?_, ?_⟩
    · simp [Alice_init, Alice_initRule]
    · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval]
  have hPubkPrem : GFact.ProtoFact Fact.Pubk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩),
       registry.theory.normTerm (pkT ((dt[p]'hp).valuation ⟨4⟩))] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Alice_init, Alice_initRule]
    · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval, pkT]
  refine ⟨?_, ?_⟩
  · have := (sk_const_fresh htr hpre0 hSkPrem).1
    rw [← hav] at this
    simpa [valOf, hna] using this
  · have := pubk_const htr hpre0 hPubkPrem
    rw [← hbv] at this
    simpa [valOf, hnb] using this

/-- The initiator's first state fact inherits the public names of its session
setup (`Alice_send` is its only producer and copies them across). -/
theorem stAlice1_const {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) :
    a.IsConst ∧ b.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hna, hnb, hnka, hnkb, hnx⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩]).evalT registry.theory
        (valOf [r, a, b, ka, kb, x]) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, valOf, hnr, hna, hnb, hnka, hnkb, hnx] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩])).rules = [Alice_send] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Alice_send, Alice_sendRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
    GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
    GFactPattern.eval, GTermPattern.eval_metaVar] at hconcl
  rcases hconcl with hSt | hOut
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true,
      true_and] at hSt
    obtain ⟨_, hav, hbv, _, _, _⟩ := hSt
    have hSetupPrem : GFact.ProtoFact Fact.Setup_Alice
        [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨4⟩)] ∈ s0 := by
      apply hprem
      rw [GStep.mem_premise, hrule]
      refine ⟨.ProtoFact Fact.Setup_Alice [.metaVar ⟨0⟩, .metaVar ⟨1⟩,
        .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩], ?_, ?_⟩
      · simp [Alice_send, Alice_sendRule]
      · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
          GFact.mapTerms, GFactPattern.eval]
    obtain ⟨hca, hcb⟩ := setupAlice_const htr hpre0 hSetupPrem
    refine ⟨?_, ?_⟩
    · rw [← hav] at hca; simpa [valOf, hna] using hca
    · rw [← hbv] at hcb; simpa [valOf, hnb] using hcb
  · exact absurd hOut (by simp)

/-! ## What the network can carry -/

/-- Normalization is argument-wise on `"g"^e` too: a constant base cannot absorb an
exponent, so nothing merges.

`exp` is the one head the gates of `norm_argwise` exclude, because it is where the AC base
normalizes; so this is the one place the layered carrier has to be taken apart.  It comes
apart in two steps: `exp` carries no destructor rule, so the combined constructor *is* the
base's there (`destrTop_of_none`); and the base merges nothing over a constant base
(`DH.dhNorm_exp_of_base`).  The recursive calls push through the layer untouched, because
a combined normal form is already AC-normal (`RTheory.rNorm_ac`). -/
theorem norm_exp_g (e : Term) :
    registry.theory.normTerm (expT gT e) =
      expT gT (registry.theory.normTerm e) := by
  -- `exp` is not a destructor head, so the destructor layer is transparent there.
  have hnone : destructors.ruleFor Fun.exp = none :=
    ruleFor_none_of_nonDestructor (by decide)
  -- the generator cannot itself be an exponentiation …
  have hbase : ¬ TamaleanTheories.DH.Fix.IsExpApp Fun.exp
      (TamaleanTheories.DH.dhNorm Fun.exp (gT : Term)) := by
    intro h
    obtain ⟨a, b, hab⟩ := h
    simp [gT, TamaleanTheories.DH.dhNorm] at hab
  -- … and the exponent's combined normal form is already AC-normal, so the base's
  -- normalizer fixes it.
  have hac : AC.acNorm (AC.towerSpec₁ Fun.exp) (rtheory.rNorm e) = rtheory.rNorm e :=
    rtheory.rNorm_ac e
  have key := TamaleanTheories.DH.dhNorm_exp_of_base
    (TSig := protocolSig.toGTermSignature) Fun.exp gT (rtheory.rNorm e) hbase
  simp only [TamaleanTheories.DH.dhNorm, AC.acNorm_func, List.map_cons, List.map_nil] at key
  rw [show AC.acNorm (AC.towerSpec₁ Fun.exp) (gT : Term) = gT from rfl, hac] at key
  show destrTop (RTheory.ofAC (AC.towerSpec₁ Fun.exp)) destructors Fun.exp
      [gT, rtheory.rNorm e] = GTerm.func Fun.exp [gT, rtheory.rNorm e]
  rw [destrTop_of_none _ _ hnone]
  exact key

/-- Normalization fixes constants. -/
theorem norm_const (c : String) :
    registry.theory.normTerm ((.const c : Term)) = .const c := rfl

/-- Fresh atoms are unpeelable, in the form the output analysis needs. -/
theorem not_peelable_of_isFresh {t : Term} (h : t.IsFresh) :
    ¬ ExtractionPath.Peelable t := by
  rintro (⟨m, k, heq⟩ | ⟨_, _, _, _, _, heq⟩)
  · exact h.not_func Fun.sign [m, k] heq
  · exact h.not_func Fun.format _ heq

/-- Reachability before a bound is monotone in the bound. -/
theorem ReachableFactBefore.mono {dt : GDetailedTrace protocolSig} {b b' : Nat}
    (hb : b ≤ b') {f : GFact protocolSig}
    (h : ReachableFactBefore registry dt b f) :
    ReachableFactBefore registry dt b' f := by
  obtain ⟨j, hj, rest⟩ := h
  exact ⟨j, Nat.lt_of_lt_of_le hj hb, rest⟩

/-- **The five reachable output shapes.**  Every reachable `Out(o)` either
carries a term no destructor can act on — `pk(sk)`, a compromised long-term key,
or a raw DH share — or is one of the two honest signed wire messages.  In the
latter case its tag is a constant, both endpoint names are public names, and its
attacker-supplied field is reachable from a term the attacker constructed
(`Bob_recvAndSend` takes that field straight from `In`, while
`Alice_recvAndSend` copies it out of the signed message she accepted). -/
theorem out_classification {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {o : Term} (hOut : GFact.Out o ∈ state) :
    ¬ ExtractionPath.Peelable o ∨
    ∃ tag b a x e k, o = signT (formatT tag b a x (expT gT e)) k ∧
      ¬ ExtractionPath.Peelable tag ∧ b.IsConst ∧ a.IsConst ∧
      ∃ w, ReachableRaw dt i (GFact.KU w) ∧ ExtractionPath x w := by
  have hnorm : registry.theory.normTerm o = o := normTerm_of_mem_Out hpre hOut
  have hmem : (GFactPattern.Out (.metaVar ⟨0⟩)).evalT registry.theory
      (valOf [o]) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, valOf, hnorm] using hOut
  obtain ⟨p, hp, hpi, hrule, hconcl, hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.Out (.metaVar ⟨0⟩))).producer htr hpre hmem
  have hrules : (registry.rawSources
      (GFactPattern.Out (Sig := protocolSig) (.metaVar ⟨0⟩))).rules =
      [Register_key, Corrupt_Ltk, Alice_send, Alice_recvAndSend,
        Bob_recvAndSend] := by rfl
  rw [hrules] at hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory :=
    registry.step_theory htr hp
  have hoval : registry.theory.normTerm (valOf [o] ⟨0⟩) = o := by
    simpa [valOf] using hnorm
  rcases hrule with hR | hR | hR | hR | hR
  · -- Register_key: `Out(pk(~sk))`
    left
    rw [GStep.conclusion, hR] at hconcl
    simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_metaVar] at hconcl
    rcases hconcl with h | h | h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · simp only [GFact.Out.injEq] at h
      rw [← hoval, h]
      have : registry.theory.normTerm
          (GTermPattern.eval (.func Fun.pk [.metaVar ⟨0⟩]) (dt[p]'hp).valuation) =
            pkT (registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩)) := by
        simpa [pkT] using norm_pk ((dt[p]'hp).valuation ⟨0⟩)
      rw [this]
      exact ExtractionPath.not_peelable_pk _
  · -- Corrupt_Ltk: the compromised long-term key is a fresh atom
    left
    rw [GStep.conclusion, hR] at hconcl
    simp only [Corrupt_Ltk, Corrupt_LtkRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_metaVar, GFact.Out.injEq] at hconcl
    have hf := hside (GTermCondition.isFresh (.metaVar ⟨1⟩)) (by
      rw [hR]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hf
    rw [← hconcl, hoval] at hf
    exact not_peelable_of_isFresh hf
  · -- Alice_send: a raw DH share
    left
    rw [GStep.conclusion, hR] at hconcl
    simp only [Alice_send, Alice_sendRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_metaVar] at hconcl
    rcases hconcl with h | h
    · exact absurd h (by simp)
    · simp only [GFact.Out.injEq] at h
      rw [← hoval, h]
      have : registry.theory.normTerm
          (GTermPattern.eval (.func Fun.exp [.concrete (.const "g"), .metaVar ⟨5⟩])
            (dt[p]'hp).valuation) =
            expT gT (registry.theory.normTerm ((dt[p]'hp).valuation ⟨5⟩)) := by
        simpa [expT, gT] using norm_exp_g ((dt[p]'hp).valuation ⟨5⟩)
      rw [this]
      exact ExtractionPath.not_peelable_exp _ _
  · -- Alice_recvAndSend: the second honest wire message
    right
    rw [GStep.conclusion, hR] at hconcl
    simp only [Alice_recvAndSend, Alice_recvAndSendRule, List.map_cons,
      List.map_nil, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_metaVar] at hconcl
    rcases hconcl with h | h
    · exact absurd h (by simp)
    · simp only [GFact.Out.injEq] at h
      set v := (dt[p]'hp).valuation with hv
      have hshape : o = signT (formatT (.const "1")
          (registry.theory.normTerm (v ⟨1⟩)) (registry.theory.normTerm (v ⟨2⟩))
          (registry.theory.normTerm (v ⟨6⟩))
          (expT gT (registry.theory.normTerm (v ⟨5⟩))))
          (registry.theory.normTerm (v ⟨3⟩)) := by
        rw [← hoval, h]
        rw [show (GTermPattern.eval (GTermPattern.func Fun.sign
            [.func Fun.format [.concrete (.const "1"), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
              .metaVar ⟨6⟩, .func Fun.exp [.concrete (.const "g"), .metaVar ⟨5⟩]],
              .metaVar ⟨3⟩]) v) =
              signT (formatT (.const "1") (v ⟨1⟩) (v ⟨2⟩) (v ⟨6⟩)
                (expT gT (v ⟨5⟩))) (v ⟨3⟩) from by
          simp [signT, formatT, expT, gT, GTermPattern.eval]]
        rw [norm_sign, norm_format, norm_exp_g]
        rfl
      refine ⟨_, _, _, _, _, _, hshape, ExtractionPath.not_peelable_const "1",
        ?_, ?_, ?_⟩
      · -- Alice's own name
        have hStPrem : GFact.ProtoFact Fact.St_Alice_1
            [registry.theory.normTerm (v ⟨0⟩), registry.theory.normTerm (v ⟨1⟩),
             registry.theory.normTerm (v ⟨2⟩), registry.theory.normTerm (v ⟨3⟩),
             registry.theory.normTerm (v ⟨4⟩),
             registry.theory.normTerm (v ⟨5⟩)] ∈ s0 := by
          apply hprem
          rw [GStep.mem_premise, hR]
          refine ⟨.ProtoFact Fact.St_Alice_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩,
            .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩], ?_, ?_⟩
          · simp [Alice_recvAndSend, Alice_recvAndSendRule]
          · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
              GFact.mapTerms, GFactPattern.eval, hv]
        exact (stAlice1_const htr hpre0 hStPrem).1
      · have hStPrem : GFact.ProtoFact Fact.St_Alice_1
            [registry.theory.normTerm (v ⟨0⟩), registry.theory.normTerm (v ⟨1⟩),
             registry.theory.normTerm (v ⟨2⟩), registry.theory.normTerm (v ⟨3⟩),
             registry.theory.normTerm (v ⟨4⟩),
             registry.theory.normTerm (v ⟨5⟩)] ∈ s0 := by
          apply hprem
          rw [GStep.mem_premise, hR]
          refine ⟨.ProtoFact Fact.St_Alice_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩,
            .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩], ?_, ?_⟩
          · simp [Alice_recvAndSend, Alice_recvAndSendRule]
          · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
              GFact.mapTerms, GFactPattern.eval, hv]
        exact (stAlice1_const htr hpre0 hStPrem).2
      · -- the copied field comes out of the message Alice accepted
        refine ⟨signT (formatT (.const "0") (registry.theory.normTerm (v ⟨2⟩))
            (registry.theory.normTerm (v ⟨1⟩))
            (expT gT (registry.theory.normTerm (v ⟨5⟩)))
            (registry.theory.normTerm (v ⟨6⟩)))
            (registry.theory.normTerm (v ⟨4⟩)), ?_, ?_⟩
        · have hInPrem : GFact.In (signT (formatT (.const "0")
              (registry.theory.normTerm (v ⟨2⟩))
              (registry.theory.normTerm (v ⟨1⟩))
              (expT gT (registry.theory.normTerm (v ⟨5⟩)))
              (registry.theory.normTerm (v ⟨6⟩)))
              (registry.theory.normTerm (v ⟨4⟩))) ∈ s0 := by
            apply hprem
            rw [GStep.mem_premise, hR]
            refine ⟨.In (.func Fun.sign [.func Fun.format [.concrete (.const "0"),
              .metaVar ⟨2⟩, .metaVar ⟨1⟩,
              .func Fun.exp [.concrete (.const "g"), .metaVar ⟨5⟩],
              .metaVar ⟨6⟩], .metaVar ⟨4⟩]), ?_, ?_⟩
            · simp [Alice_recvAndSend, Alice_recvAndSendRule]
            · simp only [GFactPattern.evalT, htheory,
                registry.theory.normFact_eq, GFact.mapTerms, GFactPattern.eval]
              rw [show (GTermPattern.eval (GTermPattern.func Fun.sign
                  [.func Fun.format [.concrete (.const "0"), .metaVar ⟨2⟩,
                    .metaVar ⟨1⟩,
                    .func Fun.exp [.concrete (.const "g"), .metaVar ⟨5⟩],
                    .metaVar ⟨6⟩], .metaVar ⟨4⟩]) v) =
                    signT (formatT (.const "0") (v ⟨2⟩) (v ⟨1⟩)
                      (expT gT (v ⟨5⟩)) (v ⟨6⟩)) (v ⟨4⟩) from by
                simp [signT, formatT, expT, gT, GTermPattern.eval]]
              rw [norm_sign, norm_format, norm_exp_g, norm_const]
          exact ReachableRaw.mono (Nat.le_of_lt hpi) (in_ku htr hpre0 hInPrem)
        · exact .ex5 (.extract (.refl _))
  · -- Bob_recvAndSend: the first honest wire message
    right
    rw [GStep.conclusion, hR] at hconcl
    simp only [Bob_recvAndSend, Bob_recvAndSendRule, List.map_cons,
      List.map_nil, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFactPattern.evalT, htheory, registry.theory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_metaVar] at hconcl
    rcases hconcl with h | h
    · exact absurd h (by simp)
    · simp only [GFact.Out.injEq] at h
      set v := (dt[p]'hp).valuation with hv
      have hshape : o = signT (formatT (.const "0")
          (registry.theory.normTerm (v ⟨1⟩)) (registry.theory.normTerm (v ⟨2⟩))
          (registry.theory.normTerm (v ⟨6⟩))
          (expT gT (registry.theory.normTerm (v ⟨5⟩))))
          (registry.theory.normTerm (v ⟨3⟩)) := by
        rw [← hoval, h]
        rw [show (GTermPattern.eval (GTermPattern.func Fun.sign
            [.func Fun.format [.concrete (.const "0"), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
              .metaVar ⟨6⟩, .func Fun.exp [.concrete (.const "g"), .metaVar ⟨5⟩]],
              .metaVar ⟨3⟩]) v) =
              signT (formatT (.const "0") (v ⟨1⟩) (v ⟨2⟩) (v ⟨6⟩)
                (expT gT (v ⟨5⟩))) (v ⟨3⟩) from by
          simp [signT, formatT, expT, gT, GTermPattern.eval]]
        rw [norm_sign, norm_format, norm_exp_g]
        rfl
      have hSetupPrem : GFact.ProtoFact Fact.Setup_Bob
          [registry.theory.normTerm (v ⟨0⟩), registry.theory.normTerm (v ⟨1⟩),
           registry.theory.normTerm (v ⟨2⟩), registry.theory.normTerm (v ⟨3⟩),
           registry.theory.normTerm (v ⟨4⟩)] ∈ s0 := by
        apply hprem
        rw [GStep.mem_premise, hR]
        refine ⟨.ProtoFact Fact.Setup_Bob [.metaVar ⟨0⟩, .metaVar ⟨1⟩,
          .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩], ?_, ?_⟩
        · simp [Bob_recvAndSend, Bob_recvAndSendRule]
        · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
            GFact.mapTerms, GFactPattern.eval, hv]
      obtain ⟨hcb, hca⟩ := setupBob_const htr hpre0 hSetupPrem
      refine ⟨_, _, _, _, _, _, hshape, ExtractionPath.not_peelable_const "0",
        hcb, hca, registry.theory.normTerm (v ⟨6⟩), ?_, .refl _⟩
      have hInPrem : GFact.In (registry.theory.normTerm (v ⟨6⟩)) ∈ s0 := by
        apply hprem
        rw [GStep.mem_premise, hR]
        refine ⟨.In (.metaVar ⟨6⟩), ?_, ?_⟩
        · simp [Bob_recvAndSend, Bob_recvAndSendRule]
        · simp [GFactPattern.evalT, htheory, registry.theory.normFact_eq,
            GFact.mapTerms, GFactPattern.eval, hv]
      exact ReachableRaw.mono (Nat.le_of_lt hpi) (in_ku htr hpre0 hInPrem)

/-! ## The deconstruction bound

The two claims below are mutually recursive and are therefore proved by a
single strong induction on trace position: resolving construction knowledge of
a signature needs the deconstruction bound on the output it came from, and the
`In`-supplied field of an honest output is resolved by the construction bound.
Every appeal to the induction hypothesis moves strictly earlier in the trace,
which is exactly the well-foundedness Tamarin's `lemma types [sources]`
supplies by its own induction. -/

/-- What the attacker can have of `u` strictly before `b`: a network receipt, or
construction knowledge. -/
def Known (dt : GDetailedTrace protocolSig) (b : Nat) (u : Term) : Prop :=
  ReachableRaw dt b (GFact.Out u) ∨ ReachableRaw dt b (GFact.KU u)

/-- Attacker knowledge is monotone in the bound. -/
theorem Known.mono {dt : GDetailedTrace protocolSig} {b b' : Nat} (hb : b ≤ b')
    {u : Term} (h : Known dt b u) : Known dt b' u :=
  h.imp (ReachableRaw.mono hb) (ReachableRaw.mono hb)

/-- A signature application — the shape of every signed wire message. -/
def SignHeaded (t : Term) : Prop := ∃ m k, t = signT m k

private theorem map_eq_self_pointwise {g : Term → Term} :
    ∀ {l : List Term}, l.map g = l → ∀ a ∈ l, g a = a := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons b bs ihl =>
      intro h a ha
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h.1
      · exact ihl h.2 a ha'

/-- Subterms of a normalized constructor application are normalized. -/
theorem norm_args_of_norm {f : Fun} (hf : rtheory.isOpaque f = true) {args : List Term}
    (h : registry.theory.normTerm (.func f args) = .func f args) :
    ∀ a ∈ args, registry.theory.normTerm a = a := by
  rw [norm_argwise hf] at h
  have hargs : args.map registry.theory.normTerm = args := by
    injection h
  exact map_eq_self_pointwise hargs

/-- **The deconstruction bound for signed messages.**  A signature the attacker
can deconstruct out of anything he knows — construction knowledge (first claim)
or a network output (second claim) — is itself something he received or
constructed.

This is the model's `sources` invariant: it cuts every partial deconstruction
chain, because the only way into the interior of an honest wire message is
through a field the attacker himself supplied. -/
theorem deconstruction_bound {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (i : Nat) :
    (∀ state : GState protocolSig,
        GSteps registry initialState (dt.take i) state →
        ∀ t u : Term, GFact.KU t ∈ state → ExtractionPath u t → SignHeaded u →
          Known dt (i + 1) u) ∧
    (∀ state : GState protocolSig,
        GSteps registry initialState (dt.take i) state →
        ∀ o u : Term, GFact.Out o ∈ state → ExtractionPath u o → SignHeaded u →
          Known dt (i + 1) u) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  refine ⟨?_, ?_⟩
  · -- construction knowledge
    intro state hpre t u hKU path hsign
    have hnt : registry.theory.normTerm t = t := by
      simpa [registry.theory.normFact_eq, GFact.mapTerms] using
        normFact_of_mem hpre hKU
    rcases path.head_cases with rfl | ⟨mid, hchild, hchain⟩
    · exact .inr ⟨i, Nat.lt_succ_self i, state, hpre, hKU⟩
    · -- the attacker deconstructed a term he built or coerced
      obtain ⟨f, args, hf, rfl, hmid⟩ :
          ∃ (f : Fun) (args : List Term), rtheory.isOpaque f = true ∧ t = .func f args ∧
            mid ∈ args := by
        rcases hchild with ⟨k, hk⟩ | ⟨a₂, a₃, a₄, a₅, hk⟩ |
            ⟨a₁, a₃, a₄, a₅, hk⟩ | ⟨a₁, a₂, a₄, a₅, hk⟩ |
            ⟨a₁, a₂, a₃, a₅, hk⟩ | ⟨a₁, a₂, a₃, a₄, hk⟩
        · exact ⟨.sign, [mid, k], by decide, hk, by simp⟩
        · exact ⟨.format, [mid, a₂, a₃, a₄, a₅], by decide, hk, by simp⟩
        · exact ⟨.format, [a₁, mid, a₃, a₄, a₅], by decide, hk, by simp⟩
        · exact ⟨.format, [a₁, a₂, mid, a₄, a₅], by decide, hk, by simp⟩
        · exact ⟨.format, [a₁, a₂, a₃, mid, a₅], by decide, hk, by simp⟩
        · exact ⟨.format, [a₁, a₂, a₃, a₄, mid], by decide, hk, by simp⟩
      have hKU' : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state := by
        rw [hnt]; exact hKU
      rcases ku_nonExp_sources f hf args htr hpre hKU' with hKD | hargs
      · -- coerced from destruction knowledge: anchor it to an output
        obtain ⟨j, hj, sj, hprej, hmem⟩ := hKD
        have hmem' : GFact.KD (.func f args) ∈ sj := by
          simpa [registry.theory.normFact_eq, GFact.mapTerms, hnt] using hmem
        obtain ⟨o, ⟨j', hj', sj', hprej', hOut'⟩, hto⟩ | ⟨b, e, hbe⟩ :=
          kd_anchored htr j hprej hmem'
        rotate_left
        · -- an exponentiation has an opaque head only if it is not `exp`
          simp only [expT, GTerm.func.injEq] at hbe
          rw [hbe.1] at hf
          exact absurd hf (by decide)
        have hlt : j' < i := Nat.lt_trans hj' hj
        exact Known.mono (by omega)
          ((ih j' hlt).2 sj' hprej' o u hOut' (path.trans hto) hsign)
      · -- built from its arguments: the child was known already
        obtain ⟨j, hj, sj, hprej, hmem⟩ := hargs mid hmid
        have hnmid : registry.theory.normTerm mid = mid :=
          norm_args_of_norm hf hnt mid hmid
        have hmem' : GFact.KU mid ∈ sj := by
          simpa [registry.theory.normFact_eq, GFact.mapTerms, hnmid] using hmem
        exact Known.mono (by omega)
          ((ih j hj).1 sj hprej mid u hmem' hchain hsign)
  · -- network outputs
    intro state hpre o u hOut path hsign
    rcases out_classification htr hpre hOut with hnp | ⟨tag, b, a, x, e, k,
      rfl, hntag, hcb, hca, w, hKUw, hpx⟩
    · -- nothing to deconstruct: the output is the requested term, so it is not
      -- a signature after all
      rw [path.eq_of_not_peelable hnp] at hsign
      exact absurd (Or.inl hsign : ExtractionPath.Peelable _) hnp
    · rcases path.honest_out_cases hntag with h | h | h | h | h | h | h
      · exact .inl ⟨i, Nat.lt_succ_self i, state, hpre, h ▸ hOut⟩
      · obtain ⟨m, k', hmk⟩ := hsign
        rw [h] at hmk
        exact absurd hmk (by simp [signT, formatT])
      · rw [h] at hsign
        exact absurd (Or.inl hsign : ExtractionPath.Peelable tag) hntag
      · obtain ⟨m, k', hmk⟩ := hsign
        rw [h.eq_of_not_peelable
          (ExtractionPath.not_peelable_of_isConst hcb)] at hmk
        rw [hmk] at hcb
        exact absurd hcb (by simp [signT, GTerm.IsConst])
      · obtain ⟨m, k', hmk⟩ := hsign
        rw [h.eq_of_not_peelable
          (ExtractionPath.not_peelable_of_isConst hca)] at hmk
        rw [hmk] at hca
        exact absurd hca (by simp [signT, GTerm.IsConst])
      · obtain ⟨j, hj, sj, hprej, hmemw⟩ := hKUw
        exact Known.mono (by omega)
          ((ih j hj).1 sj hprej w u hmemw (h.trans hpx) hsign)
      · obtain ⟨m, k', hmk⟩ := hsign
        rw [h] at hmk
        exact absurd hmk (by simp [signT, expT])

/-! ## The source theorem -/

/-- **The signed-message `KD` source.**  Destruction knowledge of a signature is
sourced by exactly two cases: the signature was output on the network, or the
attacker knew the signing key.

Every partial deconstruction is gone: by `deconstruction_bound` the signature
must have been received or constructed, and a constructed signature needs its
key (`ku_nonExp_sources`).  The residual construction-from-destruction
alternative is closed by strong induction on trace position — each turn of the
`KU`/`KD` cycle is strictly earlier. -/
theorem signed_kd_sources {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {state : GState protocolSig},
      GSteps registry initialState (dt.take i) state →
      ∀ {m k : Term}, GFact.KD (signT m k) ∈ state →
        ReachableFactBefore registry dt i (GFact.Out (signT m k)) ∨
          ReachableFactBefore registry dt i (GFact.KU k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro state hpre m k hKD
    obtain ⟨o, ⟨j, hj, sj, hprej, hOut⟩, hpath⟩ | ⟨b, e, hbe⟩ := kd_anchored htr i hpre hKD
    rotate_left
    · exact absurd hbe (by simp [signT, expT])
    rcases (deconstruction_bound htr j).2 sj hprej o (signT m k) hOut hpath
        ⟨m, k, rfl⟩ with hrecv | hbuilt
    · exact .inl (ReachableFactBefore.mono (by omega)
        (ReachableRaw.toBefore hrecv))
    · obtain ⟨j', hj', sj', hprej', hmem⟩ := hbuilt
      have hnorm : registry.theory.normTerm (signT m k) = signT m k := by
        simpa [registry.theory.normFact_eq, GFact.mapTerms] using
          normFact_of_mem hprej' hmem
      have hKU' : GFact.KU (registry.theory.normTerm
          (.func Fun.sign [m, k])) ∈ sj' := by
        rw [show (.func Fun.sign [m, k] : Term) = signT m k from rfl, hnorm]
        exact hmem
      rcases ku_nonExp_sources Fun.sign (by decide) [m, k] htr hprej' hKU' with
          hKD' | hargs
      · -- coerced from destruction knowledge, strictly earlier
        obtain ⟨j'', hj'', sj'', hprej'', hmem''⟩ := hKD'
        have hnormU : registry.theory.normTerm (.func Fun.sign [m, k]) =
            .func Fun.sign [m, k] := hnorm
        have hmem''' : GFact.KD (signT m k) ∈ sj'' := by
          simpa [registry.theory.normFact_eq, GFact.mapTerms, hnormU]
            using! hmem''
        have hlt : j'' < i := by omega
        exact (ih j'' hlt hprej'' hmem''').imp
          (ReachableFactBefore.mono (by omega))
          (ReachableFactBefore.mono (by omega))
      · exact .inr (ReachableFactBefore.mono (by omega) (hargs k (by simp)))

/-! ## The checked refinement -/

private abbrev TermPattern := protocolSig.GTermPattern

private abbrev mvP (i : Nat) : TermPattern := .metaVar ⟨i⟩

/-- Two source cases for a signature's destruction knowledge: it was output, or
its signing key was known. -/
def signedKDAlternatives (m k : TermPattern)
    (_ctx : Refutation.Checker.Ctx protocolSig) :
    Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := "signed message received from the network"
      ingredientFacts := [.Out (.func Fun.sign [m, k])] },
    { description := "signature forged with a known signing key"
      ingredientFacts := [.KU k] }]

/-- `signed_kd_sources` in the interface the checked search consumes. -/
def signedKDRefined (m k : TermPattern) :
    RefinedSources registry (.KD (.func Fun.sign [m, k])) where
  alternatives := signedKDAlternatives m k
  sound := by
    intro dt htr _hfu ctx cases hcases querySlot hknowledge hreal
    simp only [signedKDAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
    have hq : querySlot.val < Refutation.Checker.ctxSlotCeil ctx :=
      Refutation.Checker.slot_lt_ctxSlotCeil hknowledge
        (by simp [Refutation.Checker.Constraint.timeMetas])
    have hshape : registry.theory.normTerm (signT (m.eval tv) (k.eval tv)) =
        signT (registry.theory.normTerm (m.eval tv))
          (registry.theory.normTerm (k.eval tv)) :=
      norm_sign (m.eval tv) (k.eval tv)
    have hKD' : GFact.KD (signT (registry.theory.normTerm (m.eval tv))
        (registry.theory.normTerm (k.eval tv))) ∈ state := by
      rw [← hshape]
      simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, signT] using hKD
    rcases signed_kd_sources htr (iv querySlot) hpre hKD' with hOut | hKU
    · refine ⟨{ description := "signed message received from the network"
                ingredientFacts := [.Out (.func Fun.sign [m, k])] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
      intro F hF
      simp only [List.mem_singleton] at hF
      subst F
      simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, GTermPattern.eval_func, signT, hshape,
        registry.theory.normTerm_idempotent] using! hOut
    · refine ⟨{ description := "signature forged with a known signing key"
                ingredientFacts := [.KU k] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
      intro F hF
      simp only [List.mem_singleton] at hF
      subst F
      simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, registry.theory.normTerm_idempotent] using hKU

/-- The schema: every `KD(sign(_, _))` query resolves to the two cases above. -/
def signedKDSources : SourceRefinement registry where
  pattern := .KD (.func Fun.sign [mvP 0, mvP 1])
  sourcesFor := fun σ =>
    let m := (mvP 0).subst σ.toSubst
    let k := (mvP 1).subst σ.toSubst
    { registry.rawSources (.KD (.func Fun.sign [m, k])) with
      refined := some (signedKDRefined m k) }

/-- **The constructor-head freshness law.**  `registry.theory.freshSafe` is `false` (the
carrier has rules), but the *conditional* law still holds: the AC base never normalizes to
a fresh atom, and no non-destructor head carries a destructor rule.  This is what the
`_of_constructors` variants of the atomic `KU` source analysis ask for. -/
theorem freshSafeOnConstructors : registry.theory.FreshSafeOnConstructors :=
  GRuleRegistry.freshSafeOnConstructors_of_ofAC_destructors (registry := registry)
    rfl (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))

/-! ### The atomic `KU` catch-all, made theory-aware

`AtomicSources.honestFreshKUSources` is theory-agnostic in its *soundness* but
not in its *guard*: `honestFreshSlot?` looks for a `frPremise t slot`
constraint carrying the query term **syntactically**.  Under a normalizing
theory the checker never gets to bind a producer's parameters to the query's
terms (`producerBranches` only calls `matchFactPat` under
`Refutation.Checker.sharpFactGate`); it freshens the rule's
metavariables and records an equation instead.  So for this registry the
context says `frPremise ?5 @1` together with `?5 = ?4`, and the generic guard
never fires on a `KU(?4)` query.

The guard below closes the generic one under one context equation, which is
exactly the gap.  Soundness is unchanged: a context equation denotes equality
of *normalized* evaluations (`FormulaAtom.evalT` at `mEq` is
`GTheory.TermEq`), which is the same ground term the freshness witness is
about. -/

/-- Terms the context equates with `t` in one step, either orientation. -/
private def eqStep (t : TermPattern) (ctx : Refutation.Checker.Ctx protocolSig) :
    List TermPattern :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.mEq a b)) =>
        if a = t then some b else if b = t then some a else none
    | _ => none

private theorem eqStep_mem {t t' : TermPattern}
    {ctx : Refutation.Checker.Ctx protocolSig} (h : t' ∈ eqStep t ctx) :
    Refutation.Checker.Constraint.eqTerm t t' ∈ ctx ∨
      Refutation.Checker.Constraint.eqTerm t' t ∈ ctx := by
  rw [eqStep, List.mem_filterMap] at h
  obtain ⟨c, hc, heq⟩ := h
  cases c with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
  | ruleAt _ _ | conclusionAt _ _ => simp at heq
  | formula phi =>
      cases phi with
      | atom pos atom =>
          cases pos with
          | false => simp at heq
          | true =>
              cases atom with
              | action _ _ | tLt _ _ | tEq _ _ => simp at heq
              | mEq a b =>
                  simp only at heq
                  split at heq
                  next hat =>
                    simp only [Option.some.injEq] at heq
                    subst hat; subst heq
                    exact .inl hc
                  next =>
                    split at heq
                    next hbt =>
                      simp only [Option.some.injEq] at heq
                      subst hbt; subst heq
                      exact .inr hc
                    next => simp at heq
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _
      | exT _ _ => simp at heq

/-- The honest-freshness guard, closed under one context equation. -/
private def honestFreshSlotEq? (t : TermPattern)
    (ctx : Refutation.Checker.Ctx protocolSig) : Option TermPattern :=
  (t :: eqStep t ctx).find? fun t' => (AtomicSources.honestFreshSlot? t' ctx).isSome

private theorem honestFreshUse_of_eq {dt : GDetailedTrace protocolSig}
    {tv : protocolSig.TermValuation} {iv : TimeValuation}
    {ctx : Refutation.Checker.Ctx protocolSig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {t t' : TermPattern}
    (h : honestFreshSlotEq? t ctx = some t') :
    HonestFreshUse dt (registry.theory.normTerm (t.eval tv)) := by
  have hmem : t' ∈ t :: eqStep t ctx := List.mem_of_find?_eq_some h
  have hguard : (AtomicSources.honestFreshSlot? t' ctx).isSome = true := by
    simpa using List.find?_some h
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hguard
  have huse := AtomicSources.honestFreshUse_of_slot henv hslot
  rcases List.mem_cons.mp hmem with rfl | hstep
  · exact huse
  · have heq : registry.theory.normTerm (t.eval tv) =
        registry.theory.normTerm (t'.eval tv) := by
      rcases eqStep_mem hstep with hc | hc
      · simpa [Refutation.Checker.Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT, GTheory.TermEq] using! henv _ hc
      · have hsym : registry.theory.normTerm (t'.eval tv) =
            registry.theory.normTerm (t.eval tv) := by
          simpa [Refutation.Checker.Constraint.holds, NNFFormula.evalT,
            FormulaAtom.evalT, GTheory.TermEq] using! henv _ hc
        exact hsym.symm
    rw [heq]
    exact huse

/-- The single surviving case, under the equation-closed guard. -/
def dhHonestFreshKUAlternatives (t : TermPattern)
    (ctx : Refutation.Checker.Ctx protocolSig) :
    Option (List (FactSourceCase protocolSig)) :=
  match honestFreshSlotEq? t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD"
              ingredientFacts := [.KD t] }]

/-- The theory-aware atomic `KU` refinement. -/
def dhHonestFreshKURefined (t : TermPattern) : RefinedSources registry (.KU t) where
  alternatives := dhHonestFreshKUAlternatives t
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    simp only [dhHonestFreshKUAlternatives] at hcases
    cases hslot : honestFreshSlotEq? t ctx with
    | none => rw [hslot] at hcases; simp at hcases
    | some t' =>
        rw [hslot] at hcases
        simp only [Option.some.injEq] at hcases
        subst cases
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨state, hpre, hKU⟩ := henv _ hknow
        have huse := honestFreshUse_of_eq henv hslot
        have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
          simpa [GFactPattern.evalT, registry.theory.normFact_eq,
            GFactPattern.eval, GFact.mapTerms] using hKU
        have hKD := AtomicSources.honestFresh_KU_source_KD_of_constructors
          registry_standard (GRuleRegistry.frFromFresh_of_B (by decide)) htr hfu hpre
          huse hKU' freshSafeOnConstructors
        refine ⟨{ description := "honest fresh value learned via KD"
                  ingredientFacts := [.KD t] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
          (Refutation.Checker.slot_lt_ctxSlotCeil hknow
            (by simp [Refutation.Checker.Constraint.timeMetas]))
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The `KU` catch-all of this model.**  Matches every `KU` query; declines
unless the context pins the term — up to one context equation — to an honest
`Fr` consumption. -/
def dhHonestFreshKUSources : SourceRefinement registry where
  pattern := .KU (mvP 0)
  sourcesFor := fun σ =>
    let t := (mvP 0).subst σ.toSubst
    { registry.rawSources (.KU t) with
      refined := some (dhHonestFreshKURefined t) }

/-- The generic honest-freshness `KU` source, instantiated for this registry.
It is the single `KU` catch-all of the list below: it matches every `KU` query
and declines (falling back to the raw producer split) unless the context pins
the term to an honest `Fr` consumption. -/
def honestFreshKUSources : SourceRefinement registry :=
  AtomicSources.honestFreshKUSources_of_constructors registry registry_standard
    (GRuleRegistry.frFromFresh_of_B (by decide)) freshSafeOnConstructors

/-! ### The alias-aware catch-all

`dhHonestFreshKUSources` above closes the generic guard under *one* context
equation.  That is still not enough for this model.  The search that pins Bob's
signing key reaches a context holding

    frPremise ?21 @4,   pk(?21) = pk(?20),   ?20 = ?14,   ?14 = ?7

with the query `KU(?7)`: a three-link chain whose first link is a **congruence**,
recorded between two `pk` applications rather than between their arguments.
`checkDecomposeTermEqReduction` would peel it, but it opens with
`Refutation.Checker.sharpTermGate`, which `TamaleanTheories.DH.theory` fails at `pk`, so no
reduction ever puts `?21 = ?20` into the context.  `AtomicSources`' closure peels
congruences itself, at the symbols a flag marks — and the flag needs the side
condition below, which is exactly what fails at `exp` and at the six destructor heads. -/

/-- **Every opaque head is injective modulo the combined theory.**  `rtheory.isOpaque`
is the carrier's own gate: true away from `exp` (where the AC base merges exponents) and
away from the six destructor heads (where `extract(sign(m,k))` collapses).  The former
flag `fun f => decide (f ≠ Fun.exp)` is no longer sound — at `f = .extract` two equal
normal forms say nothing about the arguments. -/
theorem headInjective_nonExp :
    AtomicSources.HeadInjective registry.theory rtheory.isOpaque :=
  TamaleanCore.GTheory.ofRTheory_headInjective rtheory

/-- The generic **alias-aware** honest-freshness `KU` source, instantiated for
this registry with `exp` and the six destructor heads excluded from congruence peeling
(the carrier's own `isOpaque` gate).  It is the single
`KU` catch-all of the list below: it matches every `KU` query and declines
(falling back to the raw producer split) unless the context joins the term to an
honest `Fr` consumption. -/
def honestFreshKUAliasedSources : SourceRefinement registry :=
  AtomicSources.honestFreshKUAliasedSources_of_constructors registry registry_standard
    (GRuleRegistry.frFromFresh_of_B (by decide))
    rtheory.isOpaque headInjective_nonExp freshSafeOnConstructors

/-! ### Regression: the guard on the chain the search actually produces

Not a hand-picked context: these five constraints are copied off the goal the
interactive search displays after `refute_enter` / `chase` / `origin Commit` /
`chase St_Alice_1` / `chase Setup_Alice` / `chase Pubk`, with the constraints
that play no part in the guard dropped. -/

/-- The chain the signed-DH search records when it pins Bob's signing key: an
honest `Fr` consumption at a `Register_key` step, a `pk` congruence, and two
plain equations up to the key the `In` premise carries. -/
def aliasChainCtx : Refutation.Checker.Ctx protocolSig :=
  [ .frPremise (mvP 21) ⟨4⟩,
    .ruleAt Register_key ⟨4⟩,
    Refutation.Checker.Constraint.eqTerm (.func Fun.pk [mvP 21]) (.func Fun.pk [mvP 20]),
    Refutation.Checker.Constraint.eqTerm (mvP 20) (mvP 14),
    Refutation.Checker.Constraint.eqTerm (mvP 14) (mvP 7) ]

/-- The literal guard declines: no `frPremise` carries `?7` itself. -/
example : AtomicSources.honestFreshSlot? (mvP 7) aliasChainCtx = none := by decide

/-- The one-step guard declines too: one equation only reaches `?14`. -/
example : honestFreshSlotEq? (mvP 7) aliasChainCtx = none := by decide

/-- The alias-aware guard fires — and it reduces in the **kernel** (`decide`, not
`native_decide`), which is what plan acceptance needs. -/
example :
    AtomicSources.honestFreshSlotAliased? rtheory.isOpaque (mvP 7)
      aliasChainCtx = some ⟨4⟩ := by decide

/-- **The source refinements of the signed-DH model**, in resolution order:
the structured `KD`/`KU` signature schemas and the transparent wire format
first, then the one `KU` catch-all.  `resolveSources` takes the first schema
whose pattern matches, so the catch-all must come last (a declining catch-all
does not fall through to a later schema — it falls back to raw producers). -/
def dhSourcesFull : List (SourceRefinement registry) :=
  [signedKDSources, signatureKUSources, formatKUSources, honestFreshKUAliasedSources]

/-- Register the list as this registry's default, so the tactic front-ends
resolve it without a `using` clause. -/
instance : DefaultSources registry := ⟨dhSourcesFull⟩

/-! ## Source-shape regressions -/

example :
    (signedKDAlternatives (mvP 0) (mvP 1) []).map
        (fun cases => cases.map (·.description)) =
      some ["signed message received from the network",
        "signature forged with a known signing key"] := by
  native_decide

example :
    (signedKDAlternatives (mvP 0) (mvP 1) []).map
        (fun cases => cases.map (fun c => c.ingredientFacts.length)) =
      some [1, 1] := by
  native_decide

/-- The `KD` schema matches the query the signed-DH search actually poses (the
message `Alice_recvAndSend` accepts), and resolves it to the two refined
cases rather than to the raw producer split. -/
example :
    ((registry.resolveSources dhSourcesFull
      (.KD (.func Fun.sign [.func Fun.format [.concrete (.const "0"),
        mvP 5, mvP 4, .func Fun.exp [.concrete (.const "g"), mvP 8], mvP 9],
        mvP 7]))).refined.map (fun r => (r.alternatives []).isSome)) =
      some true := by
  native_decide

/-- The `KU` catch-all declines a bare query with no freshness guard in the
context, so the search does not chase an unabstracted attacker fact. -/
example :
    ((registry.resolveSources dhSourcesFull (.KU (mvP 0))).refined.map
      (fun r => (r.alternatives []).isSome)) = some false := by
  native_decide

/-- …and engages on the alias chain above, instead of falling back to the raw
producer split.  This is the regression that the `pk` congruence peel buys: with
`dhHonestFreshKUSources` in the list instead, the same query resolves to
`some false`. -/
example :
    ((registry.resolveSources dhSourcesFull (.KU (mvP 7))).refined.map
      (fun r => (r.alternatives aliasChainCtx).isSome)) = some true := by
  native_decide

/-- The one-step catch-all really does decline the same query — the two lists
differ exactly here. -/
example :
    ((registry.resolveSources
      [signedKDSources, signatureKUSources, formatKUSources, dhHonestFreshKUSources]
      (.KU (mvP 7))).refined.map (fun r => (r.alternatives aliasChainCtx).isSome)) =
      some false := by
  native_decide

end TamaleanDHExample.Agreement
