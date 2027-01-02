module

public import Tamalean.Metatheory.Theories.NormalForm.Deduction
public import Tamalean.Metatheory.Theories.NormalForm.Mode
public import Tamalean.Metatheory.Theories.NormalForm.ModeKept
public import Tamalean.Metatheory.Theories.NormalForm.Closures
public import Tamalean.Metatheory.Theories.NormalForm.FirstKnown
public import Tamalean.Metatheory.Theories.NormalForm.Group
public import Tamalean.Metatheory.Theories.NormalForm.GroupSum
public import Tamalean.Metatheory.Theories.NormalForm.RingProduct

/-!
# A subset of Tamarin's normal-form tests over any theory

The tests, what the criteria need of a registry besides a theory's two closures, and the modes under
which a theory proves them once for both (`NormalForm/`).  The closures of an abelian group are
those of a signed sum (`GroupSum`), and that of a commutative ring at `mult` is that of a product
(`RingProduct`).
-/
