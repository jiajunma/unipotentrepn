import CombUnipotent.LeviExtension.PencilShortPair
import CombUnipotent.LeviExtension.PencilShortZero
import CombUnipotent.LeviExtension.PencilShortSign
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Derive the short normalized vector identities directly -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (x y : V)

/-- Derive the short normalized vector identities directly. -/
theorem pencil_short_normalized {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V} (T : End ℂ V) (x y : V) (he : Q.ε = 1) (hd : Q.d = 1) (hx : Q.S x = x) (hy : Q.S y = -y) (htx : T x = 0) (hty : T y = 0) (ha : Q.B x x = 1 / 2) (hb : Q.B y y = -(1 / 2)) : T (x+y) = 0 ∧ T (x-y) = 0 ∧ Q.S (x+y) = x-y ∧ Q.B (x+y) (x+y) = 0 ∧ Q.B (x-y) (x-y) = 0 ∧ Q.B (x+y) (x-y) = 1 := by
  have ho : Q.B x y = 0 := pencil_short_pair x y hd hx hy
  have hB := pencil_short_zero x y he ho ha hb
  have hS : Q.S (x + y) = x - y := (pencil_short_sign x y hx hy).1
  refine ⟨?_, ?_, hS, hB.1, hB.2.1, hB.2.2⟩
  · simp [htx, hty]
  · simp [htx, hty]

end BMSZ.Theory.LeviExtension.Effective
