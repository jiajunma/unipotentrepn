import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLChar

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {M : CoxeterMatrix B} {B' : Type u'} {M' : CoxeterMatrix B'}
variable {W W' : Type} [Group W] [Group W']
variable (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
variable {L L' : Type} [Fintype L] [Fintype L']
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The two character factors cancel on an element and its inverse. -/
theorem twistAcross_pair (e : W ≃* W') (χ : W →* ℂ) [FiniteDimensional ℂ V] (X : Representation ℂ W V) (g : W) :
    (twistAcross e χ X).character (e g) * (twistAcross e χ X).character ((e g)⁻¹) = X.character g * X.character g⁻¹ := by
  have hχ : χ g * χ g⁻¹ = 1 := by
    rw [← map_mul]
    simp
  have hinv : (e g)⁻¹ = e g⁻¹ := by
    simp
  rw [hinv, twistAcross_character e χ X g,
    twistAcross_character e χ X g⁻¹, mul_mul_mul_comm, hχ, one_mul]

end BMSZ.Counting.Hecke
