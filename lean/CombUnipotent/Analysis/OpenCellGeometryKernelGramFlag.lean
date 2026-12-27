import CombUnipotent.Analysis.OpenCellGeometryKernelGram

/-! # The isotropic flag and the metric on the intermediate quotient -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
variable {G H S X U : Type*} [Group G] [Group H] [Group S] [Group X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}
  {P : Blocks A B ι η}

/-- The positive definite metric is the auxiliary compact-picture metric.
The isotropic summand is preserved by S. Its quotient in the two-step
flag carries the trivial S action. -/
structure Flag (P : Blocks A B ι η) (Z : Type*) [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] where
  l : Z →L[ℝ] D
  inj : Function.Injective l
  kernel : ∀ z, P.p (l z) = 0
  perpendicular : ∀ z u, ⟪l z,P.j u⟫_ℝ = 0
  stable : ∀ s z, ∃ w, B (η s) (l z) = l w
  trivial : ∀ s u, ∃ z, B (η s) (P.j u) = P.j u + l z

omit [FiniteDimensional ℝ D] in
theorem inverse (h : H) (z : D) : B h⁻¹ (B h z) = z := by
  change (B h⁻¹ * B h) z = z
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

omit [FiniteDimensional ℝ D] in
theorem norm_compact {κ : X →* H} (hk : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖) (k : X) (z : D) :
    ‖B (κ k) z‖ = ‖z‖ := by
  have h := hk k⁻¹ (B (κ k) z)
  rw [map_inv κ,inverse] at h
  exact le_antisymm (hk _ _) h

namespace Flag
variable (F : Flag P Z)

def subspace (h : H) := (B h⁻¹).comp F.l

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem injective (h) : Function.Injective (F.subspace h) := by
  intro z w he
  have hv := congrArg (B (h⁻¹)⁻¹) he
  simp only [subspace,ContinuousLinearMap.comp_apply,inverse] at hv
  exact F.inj hv

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem fixed (g : G) (z : Z) : B (ι g) (F.l z) = F.l z := by
  rw [P.block]
  change P.j (A g (P.p (F.l z))) + (F.l z - P.j (P.p (F.l z))) = F.l z
  rw [F.kernel,map_zero,map_zero,sub_zero,zero_add]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem translate (s : S) (g : G) (k : H) (v : D) :
    B (η s * (ι g⁻¹ * k))⁻¹ v = B k⁻¹ (B (ι g) (B (η s⁻¹) v)) := by
  rw [mul_inv_rev,mul_inv_rev,← map_inv ι,inv_inv,← map_inv η,map_mul,map_mul]
  rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem translate_subspace (s : S) (g : G) (k : H) (z : Z) :
    ∃ w, F.subspace (η s * (ι g⁻¹ * k)) z = B k⁻¹ (F.l w) := by
  obtain ⟨w,hw⟩ := F.stable s⁻¹ z
  exact ⟨w,by rw [subspace,ContinuousLinearMap.comp_apply,translate,hw,F.fixed]⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem translate_middle (s : S) (g : G) (k : H) (u : U) :
    ∃ z, B (η s * (ι g⁻¹ * k))⁻¹ (P.j u) =
      B k⁻¹ (P.j (A g u)) + F.subspace (η s * (ι g⁻¹ * k)) z := by
  obtain ⟨z,hz⟩ := F.trivial s⁻¹ u
  obtain ⟨w,hw⟩ := F.stable s z
  refine ⟨w,?_⟩
  rw [subspace,ContinuousLinearMap.comp_apply,translate,translate,hz,← hw,map_inv η,
    inverse,map_add,P.embeds,F.fixed,map_add]

end Flag
end Gram
end BMSZ.Analysis.OpenCell.Induction
