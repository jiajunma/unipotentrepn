import CombUnipotent.CountingProof.HeckeRightType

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

/-- Trace of the pulled-back representation at an inverse. -/
theorem transport_pull_character (e : W ≃* W') [FiniteDimensional ℂ V] (X : Representation ℂ W' V) (g : W) : Representation.character (X.comp e.toMonoidHom) g⁻¹ = X.character ((e g)⁻¹) := by
  change X.character (e g⁻¹) = X.character ((e g)⁻¹)
  rw [map_inv]

end BMSZ.Counting.Hecke
