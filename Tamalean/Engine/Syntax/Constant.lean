module

public import Lean

/-!
# Constant tests

The tests that answer the same for every argument, which the engine's structures take as
defaults and the constructors of the empty theory, criteria and tables use.  Written as
`fun _ => false` where a value is built, a constant test is code of the module that builds it,
which the search, given the value, would run interpreted where that module is not precompiled;
these are the engine's, which it runs compiled.
-/

@[expose] public section

namespace Tamalean.Engine

/-- The test no value passes. -/
@[noinline] def constFalse {α : Sort _} (_ : α) : Bool := false

/-- The test every value passes. -/
@[noinline] def constTrue {α : Sort _} (_ : α) : Bool := true

/-- The test of two arguments no pair passes. -/
@[noinline] def constFalse₂ {α β : Sort _} (_ : α) (_ : β) : Bool := false

/-- The test of two arguments every pair passes. -/
@[noinline] def constTrue₂ {α β : Sort _} (_ : α) (_ : β) : Bool := true

/-- The test of three arguments nothing passes. -/
@[noinline] def constFalse₃ {α β γ : Sort _} (_ : α) (_ : β) (_ : γ) : Bool := false

/-- The test of four arguments nothing passes. -/
@[noinline] def constFalse₄ {α β γ δ : Sort _} (_ : α) (_ : β) (_ : γ) (_ : δ) : Bool := false

/-- The test of four arguments everything passes. -/
@[noinline] def constTrue₄ {α β γ δ : Sort _} (_ : α) (_ : β) (_ : γ) (_ : δ) : Bool := true

/-- The empty list, whatever the argument. -/
@[noinline] def constNil {α : Sort _} {β : Type _} (_ : α) : List β := []

@[simp] theorem constNil_apply {α : Sort _} {β : Type _} (a : α) : (constNil a : List β) = [] :=
  rfl
@[simp] theorem constFalse_apply {α : Sort _} (a : α) : constFalse a = false := rfl
@[simp] theorem constTrue_apply {α : Sort _} (a : α) : constTrue a = true := rfl
@[simp] theorem constFalse₂_apply {α β : Sort _} (a : α) (b : β) :
    constFalse₂ a b = false := rfl
@[simp] theorem constTrue₂_apply {α β : Sort _} (a : α) (b : β) :
    constTrue₂ a b = true := rfl
@[simp] theorem constFalse₃_apply {α β γ : Sort _} (a : α) (b : β) (c : γ) :
    constFalse₃ a b c = false := rfl
@[simp] theorem constFalse₄_apply {α β γ δ : Sort _} (a : α) (b : β) (c : γ) (d : δ) :
    constFalse₄ a b c d = false := rfl
@[simp] theorem constTrue₄_apply {α β γ δ : Sort _} (a : α) (b : β) (c : γ) (d : δ) :
    constTrue₄ a b c d = true := rfl

end Tamalean.Engine
