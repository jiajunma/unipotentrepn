import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneRBasis
import CombUnipotent.CountingProof.HOneStandard

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inverting a simple left column gives the corresponding right column. -/
theorem invertIndex_column (i : B) (w : W) :
    invertIndex W (actLeft cs i (standard w)) = actRight cs i (standard w⁻¹) := by
  have hinv : (cs.simple i * w)⁻¹ = w⁻¹ * cs.simple i := by
    simp
  have hlen := cs.length_inv (cs.simple i * w)
  rw [hinv] at hlen
  have hiff :
      (cs.length (w⁻¹ * cs.simple i) < cs.length w⁻¹) ↔
        (cs.length (cs.simple i * w) < cs.length w) := by
    rw [hlen, cs.length_inv w]
  rw [(simple_action cs i w).1, (simple_action cs i w⁻¹).2]
  by_cases h : cs.length (cs.simple i * w) < cs.length w
  · have h' : cs.length (w⁻¹ * cs.simple i) < cs.length w⁻¹ := hiff.mpr h
    rw [if_pos h, if_pos h']
    simp only [map_add, map_zero, map_smul, invertIndex_standard, hinv]
  · have h' : ¬cs.length (w⁻¹ * cs.simple i) < cs.length w⁻¹ :=
      fun hh => h (hiff.mp hh)
    rw [if_neg h, if_neg h']
    simp only [map_add, map_zero, map_smul, invertIndex_standard, hinv]

end BMSZ.Counting.Hecke
