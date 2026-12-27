import CombUnipotent.Analysis.OpenCellCompactDeterminant

/-! # Finite-dimensional coordinates for the normalized flag -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel ContinuousLinearMap
open scoped InnerProductSpace
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]

def normal (T : Z →L[ℝ] D) : D →L[ℝ] D :=
  ContinuousLinearMap.id ℝ D - T.comp ((Gram.matrix T).inverse.comp (adjoint T))

theorem normal_zero {T : Z →L[ℝ] D} (h : Function.Injective T) (x : D) :
    normal T x = 0 ↔ ∃ z, x = T z := by
  change x - T _ = 0 ↔ _
  constructor
  · exact fun e ↦ ⟨_,sub_eq_zero.mp e⟩
  · rintro ⟨z,rfl⟩
    change T z - T ((Gram.matrix T).inverse (adjoint T (T z))) = _
    rw [(Gram.invertible h).inverse_apply_eq.mpr
      (show adjoint T (T z) = Gram.matrix T z from rfl),sub_self]

theorem normal_orthogonal {T : Z →L[ℝ] D} (h : Function.Injective T)
    (x : D) (z : Z) : ⟪T z,normal T x⟫_ℝ = 0 := by
  let a := (Gram.matrix T).inverse (adjoint T x)
  have h₁ : adjoint T x = adjoint T (T a) := (Gram.invertible h).inverse_apply_eq.mp rfl
  change ⟪T z,x - T a⟫_ℝ = 0
  rw [inner_sub_right,← adjoint_inner_right,← adjoint_inner_right,h₁,sub_self]

theorem normal_eq {T T' : Z →L[ℝ] D} (h : Function.Injective T)
    (h' : Function.Injective T')
    (e : ∀ z, ∃ w, T z = T' w) (e' : ∀ z, ∃ w, T' z = T w) :
    normal T = normal T' := by
  ext x
  apply Gram.residual_eq h
  · intro z
    obtain ⟨w,hw⟩ := e z
    rw [hw,normal_orthogonal h']
  · obtain ⟨z,hz⟩ := e' ((Gram.matrix T').inverse (adjoint T' x))
    exact ⟨z,by rw [← hz]; exact (sub_add_cancel _ _).symm⟩

theorem smooth_normal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → Z →L[ℝ] D} (hi : ∀ x, Function.Injective (T x)) (ht : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x ↦ normal (T x)) := by
  let L : (Z →L[ℝ] D) ≃ₗᵢ[ℝ] (D →L[ℝ] Z) := adjoint
  have ha : ContDiff ℝ ∞ (fun x ↦ adjoint (T x)) := L.contDiff.comp ht
  have hm : ContDiff ℝ ∞ (fun x ↦ Gram.matrix (T x)) := ha.clm_comp ht
  have h : ContDiff ℝ ∞ (fun x ↦ (Gram.matrix (T x)).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ ContDiffAt.comp x (g := ContinuousLinearMap.inverse)
      (Gram.invertible (hi x)).contDiffAt_map_inverse hm.contDiffAt
  exact contDiff_const.sub (ht.clm_comp (h.clm_comp ha))

abbrev Coordinates (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (D →L[ℝ] D)))

def vectorize : (D →L[ℝ] D) ≃L[ℝ] Coordinates D :=
  ((Module.finBasis ℝ _).equivFun.toContinuousLinearEquiv).trans
    (EuclideanSpace.equiv _ ℝ).symm
end Compact
end BMSZ.Analysis.OpenCell
