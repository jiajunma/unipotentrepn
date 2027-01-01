import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWAct

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The two product translations agree on matched functions. -/
theorem transport_regularOperator (e : W ≃* W') (p : W × W) (a : W → ℂ) (a' : W' → ℂ) (h : ∀ x, a' (e x) = a x) (x : W) : regularOperator (e p.1, e p.2) a' (e x) = regularOperator p a x := by
  rw [regularOperator_apply, regularOperator_apply]
  simpa only [map_mul, map_inv] using h (p.1⁻¹ * x * p.2)

end BMSZ.Counting.Hecke
