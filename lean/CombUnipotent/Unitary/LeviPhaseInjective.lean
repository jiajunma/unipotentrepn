import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The block and sheet coordinates determine both input elements. -/
theorem levi_injective (m : ℕ) (g : GroupLabel) : Function.Injective (assemble m g) := by
  intro a b hab
  obtain ⟨h, x⟩ := a
  obtain ⟨k, y⟩ := b
  change (h, x.val.1, x.val.2 * correction m g.1 h) =
    (k, y.val.1, y.val.2 * correction m g.1 k) at hab
  have hhk : h = k :=
    congrArg (fun p : (Outer m)ˣ × (Sq g)ˣ × ℂˣ => p.1) hab
  subst k
  have hx : x.val.1 = y.val.1 :=
    congrArg (fun p : (Outer m)ˣ × (Sq g)ˣ × ℂˣ => p.2.1) hab
  have hz : x.val.2 = y.val.2 :=
    mul_right_cancel
      (congrArg (fun p : (Outer m)ˣ × (Sq g)ˣ × ℂˣ => p.2.2) hab)
  have hxy : x = y := Subtype.ext (Prod.ext hx hz)
  subst y
  rfl

end BMSZ.TypeA.Induction.Hermitian
