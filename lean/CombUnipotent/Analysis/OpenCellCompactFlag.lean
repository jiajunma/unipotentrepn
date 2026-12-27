import CombUnipotent.Analysis.OpenCellCompactProjection

/-! # A separating smooth function of the isotropic flag -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H S X : Type*} [Group G] [Group H] [Group S] [Group X]
  {ι : G →* H} {η : S →* H} {κ : X →* H}
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic ι η κ}

/-- Euclidean coordinates of the orthogonal projection off the transformed
isotropic summand, computed with the auxiliary positive metric. -/
def flag (Y : Gram.Witt Q A B Z) (h : H) : Coordinates D :=
  vectorize (normal (Y.flag.subspace h))

theorem flag_smooth (Y : Gram.Witt Q A B Z)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : V → H}
    (h : ContDiff ℝ ∞ (graph B ∘ p)) : ContDiff ℝ ∞ (flag Y ∘ p) :=
  vectorize.contDiff.comp (smooth_normal (fun x ↦ Y.flag.injective (p x))
    (h.snd.clm_comp contDiff_const))

theorem flag_continuous [TopologicalSpace H] (Y : Gram.Witt Q A B Z)
    (h : Continuous (graph B)) : Continuous (flag Y) := by
  have ht : Continuous Y.flag.subspace := h.snd.clm_comp continuous_const
  have hn : Continuous (fun x ↦ normal (Y.flag.subspace x)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hc : ContDiffAt ℝ ∞ (fun T : Z →L[ℝ] D ↦ normal T) (Y.flag.subspace y) := by
      let L : (Z →L[ℝ] D) ≃ₗᵢ[ℝ] (D →L[ℝ] Z) := ContinuousLinearMap.adjoint
      have ha : ContDiff ℝ ∞ L := L.contDiff
      have hm : ContDiff ℝ ∞ (Gram.matrix (Z := Z) (D := D)) := ha.clm_comp contDiff_id
      have hi := (Gram.invertible (Y.flag.injective y)).contDiffAt_map_inverse (n := ∞)
      exact contDiffAt_const.sub (contDiffAt_id.clm_comp
        ((hi.comp _ hm.contDiffAt).clm_comp ha.contDiffAt))
    exact hc.continuousAt.comp ht.continuousAt
  exact vectorize.continuous.comp hn

theorem flag_left (Y : Gram.Witt Q A B Z) (s : S) (y : H) :
    flag Y (η s⁻¹ * y) = flag Y y := by
  apply congrArg vectorize
  apply normal_eq (Y.flag.injective _) (Y.flag.injective _)
  · intro z
    obtain ⟨w,hw⟩ := Y.flag.stable s z
    refine ⟨w,?_⟩
    simp only [Gram.Flag.subspace,ContinuousLinearMap.comp_apply,mul_inv_rev,
      ← map_inv η,inv_inv,map_mul,ContinuousLinearMap.mul_def,hw]
  · intro z
    obtain ⟨w,hw⟩ := Y.flag.stable s⁻¹ z
    refine ⟨w,?_⟩
    simp only [Gram.Flag.subspace,ContinuousLinearMap.comp_apply,mul_inv_rev,
      ← map_inv η,inv_inv,map_mul,ContinuousLinearMap.mul_def]
    have e := Gram.inverse (B := B) (η s)⁻¹ (Y.flag.l z)
    rw [inv_inv] at e
    rw [← hw,map_inv η,e]

theorem flag_middle (Y : Gram.Witt Q A B Z) (g : G) (y : H) :
    flag Y (ι g⁻¹ * y) = flag Y y := by
  have he : Y.flag.subspace (ι g⁻¹ * y) = Y.flag.subspace y := by
    ext z
    simp only [Gram.Flag.subspace,ContinuousLinearMap.comp_apply,mul_inv_rev,
      ← map_inv ι,inv_inv,map_mul,ContinuousLinearMap.mul_def,Y.flag.fixed]
  rw [flag,flag,he]

theorem flag_stable (Y : Gram.Witt Q A B Z) {x y : H} (h : flag Y x = flag Y y) :
    ∀ z, ∃ w, B (x*y⁻¹) (Y.l z) = Y.l w := by
  have hh := vectorize.injective h
  intro z
  have h₀ : normal (Y.flag.subspace x) (Y.flag.subspace y z) = 0 := by
    rw [show normal (Y.flag.subspace x) = normal (Y.flag.subspace y) from hh]
    exact (normal_zero (Y.flag.injective y) _).mpr ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := (normal_zero (Y.flag.injective x) _).mp h₀
  refine ⟨w,?_⟩
  change B y⁻¹ (Y.l z) = B x⁻¹ (Y.l w) at hw
  rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hw]
  simpa only [inv_inv] using Gram.inverse (B := B) x⁻¹ (Y.l w)
end Compact
end BMSZ.Analysis.OpenCell
