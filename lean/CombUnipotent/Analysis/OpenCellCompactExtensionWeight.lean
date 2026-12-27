import CombUnipotent.Analysis.OpenCellCompactExtensionDet

/-! # Proper weights and polynomial coefficients on representatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace K] [CompactSpace K] [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H]
  [IsTopologicalGroup H] [IsTopologicalGroup G]
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace K]
  {p : J → Ω} {δ : J → ℝ≥0} {dk : Measure K}

def rep (m : G →* H) (j : X →* H) (z : X × G) := m z.2⁻¹ * j z.1
def gauge (m : G →* H) (B : H →* D →L[ℝ] D) (z : X × G) := size B (m z.2)

omit [Group X] [IsTopologicalGroup H] [IsTopologicalGroup G] in
theorem gauge_proper (hB : IsProperMap (graph B)) (hm : IsProperMap m) (M : ℝ) :
    IsCompact {z : X × G | gauge m B z ≤ M} := by
  have e : {z : X × G | gauge m B z ≤ M} =
      (Set.univ : Set X) ×ˢ ((graph B ∘ m) ⁻¹' Metric.closedBall 0 (M-1)) := by
    ext z
    simp [gauge,size,wt,Metric.mem_closedBall,dist_zero_right]
    constructor <;> intro h <;> linarith
  rw [e]
  exact isCompact_univ.prod ((hB.comp hm).isCompact_preimage (isCompact_closedBall ..))

omit [FiniteDimensional ℝ D] [IsTopologicalGroup H] [IsTopologicalGroup G]
    [TopologicalSpace G] in
theorem size_rep (m : G →* H) (hB : IsProperMap (graph B)) (hj : Continuous j) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : X × G, size B (rep m j z) ≤ C * gauge m B z := by
  obtain ⟨C,hC⟩ := (isCompact_range ((size_continuous hB).comp hj)).bddAbove
  refine ⟨max 1 C,le_max_left ..,fun z ↦ ?_⟩
  apply (size_mul B _ _).trans
  rw [map_inv,size_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self z.1)).trans (le_max_right ..))
    (size_pos _ _).le

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    [IsTopologicalGroup H] [IsTopologicalGroup J] [TopologicalSpace H] [TopologicalSpace J]
    [IsTopologicalGroup G] [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] in
theorem block_norm (M : Diagonal Y P T a b) (h : H) :
    ‖T (b h)‖ ≤ size B h := by
  refine ContinuousLinearMap.opNorm_le_bound _ (size_pos B _).le ?_
  rintro ⟨u,x⟩
  rw [M.right,Prod.norm_mk,Prod.norm_mk]
  refine max_le ?_ ?_
  · exact (le_max_left ..).trans
      (le_mul_of_one_le_left (by positivity) (size_one B _))
  · exact ((B h).le_opNorm x).trans (mul_le_mul (norm_le B _) (le_max_right ..)
      (norm_nonneg _) (size_pos _ _).le)

end Extension
end Compact
end BMSZ.Analysis.OpenCell
