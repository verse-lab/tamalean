/-!
# PROBE (every-trace-speed, not for a PR): native symbol equality for generated signatures

A model the frontend generates (`tamarin_theory`) is elaborated, not precompiled, so the
`DecidableEq` instances of its symbol types (`Fun`, `Fact`, `Action`, derived) run in the
interpreter.  The search runs natively, and each comparison of two symbols calls back into the
interpreter (`lean_apply_2` → `stub_m_aux`): about a microsecond each, against a few nanoseconds
natively.  On MinimalPSK's every-trace dead end over the depth-0 table, such calls are 45 % of the
report's time and 16 % of the search's.

The symbols of a generated signature are constructors without fields, so at runtime each is a
scalar: a boxed word `2·i + 1` for the `i`-th constructor.  `scalarDecEq inst` is `inst` for the
kernel and every proof; compiled, it compares the two words: the same word is the same symbol, and
two different scalar words are two different symbols; anything else (a value that is no scalar)
goes to `inst`.  Nothing the kernel checks reads the compiled code: the search's plans are checked
by the kernel as before, so a mistake here could only cost the search a plan, never soundness.

The fast path is taken while `probeNativeSymEq` is set; the tactics set it from the option
`tamalean.probe.nativeSymEq`.  Unset, the compiled code calls `inst`, as before.
-/

namespace Tamalean.Core.Probe

/-- Whether `scalarDecEq` compares scalar words (the tactics set it from
`tamalean.probe.nativeSymEq`). -/
initialize probeNativeSymEq : IO.Ref Bool ← IO.mkRef false

/-- The flag, read where the comparison is made (the argument keeps the read from being taken out
as a closed term and made once). -/
@[noinline] unsafe def nativeSymEqOn (_ : USize) : Bool :=
  unsafeBaseIO probeNativeSymEq.get

/-- The compiled `scalarDecEq`.  Never specialized: a copy specialized to a model's symbol type
would be compiled in the model's module, which runs interpreted. -/
@[nospecialize] unsafe def scalarDecEqImpl {α : Type} (inst : DecidableEq α) : DecidableEq α := fun a b =>
  let pa := ptrAddrUnsafe a
  let pb := ptrAddrUnsafe b
  if nativeSymEqOn pa then
    if pa == pb then .isTrue (unsafeCast ())
    else if pa % 2 == 1 && pb % 2 == 1 then .isFalse (unsafeCast ())
    else inst a b
  else inst a b

/-- **Decidable equality, compared natively on scalars**: `inst` for the kernel; compiled, see the
module's description. -/
@[implemented_by scalarDecEqImpl, reducible]
def scalarDecEq {α : Type} (inst : DecidableEq α) : DecidableEq α := inst

end Tamalean.Core.Probe
