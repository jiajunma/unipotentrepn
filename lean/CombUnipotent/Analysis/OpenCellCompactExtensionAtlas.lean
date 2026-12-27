import CombUnipotent.Analysis.OpenCellCompactExtensionWeight

/-! # The scalar extension chart from the block decomposition -/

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

variable (R₀ : OrbitModel P p i δ dk) (M : Diagonal Y P T a b)
include R₀ M

omit M [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] [CompactSpace X]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    [CompactSpace K] [T2Space Ω] in
theorem cell_eq : cell P b = p ⁻¹' (Set.range (p ∘ b)) := by
  ext t
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨h,(R₀.left s.prop _).symm⟩
  rintro ⟨h,he⟩
  exact ⟨⟨_,(R₀.quotient _ _).mp he.symm⟩,h,(inv_mul_cancel_right ..).symm⟩

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [TopologicalSpace G] [T2Space Ω] in
theorem representative_bound (hB : IsProperMap (graph B)) (hj : Continuous j)
    (hT : Continuous T) {d : ℝ} (hc : ∀ t : P, ‖c t‖ = |(planeEnd Y T t).det| ^ d) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (t : P) z k, i k = t * b (rep m j z) →
      ‖c t‖ ≤ C * gauge m B z ^ n := by
  obtain ⟨C,hC,hu⟩ := size_rep m hB hj
  have ht : Continuous (size T ∘ i) := by
    have h : Continuous (graph T) := hT.prodMk (hT.comp continuous_inv)
    exact (continuous_const.add h.norm).comp R₀.compact
  obtain ⟨R,hR⟩ := (isCompact_range ht).bddAbove
  have hr (k) : size T (i k) ≤ R := hR (Set.mem_range_self k)
  have hr' := (size_pos _ _).trans_le (hr 1)
  have hc' := zero_lt_one.trans_le hC
  obtain ⟨n,L,hL,h⟩ := scalar_polynomial M hc
  refine ⟨n,L*(R*(2*C))^n,by positivity,fun t z k he ↦ ?_⟩
  have hs (x) : size T (b x) ≤ 2 * size B x := by
    change 1 + ‖(T (b x),T (b x)⁻¹)‖ ≤ _
    rw [Prod.norm_mk,← map_inv]
    have e := block_norm M x⁻¹
    rw [size_inv] at e
    linarith [max_le (block_norm M x) e,size_one B x]
  have hm : size T t ≤ R * (2*C) * gauge m B z := by
    rw [← mul_inv_eq_iff_eq_mul.mpr he]
    refine (size_mul _ _ _).trans ?_
    rw [size_inv,mul_assoc R,mul_assoc (2 : ℝ)]
    exact mul_le_mul (hr _) ((hs _).trans (mul_le_mul_of_nonneg_left (hu z) (by norm_num)))
      (size_pos _ _).le hr'.le
  rw [mul_assoc,← mul_pow]
  exact (h t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _ _).le hm _) hL)

theorem atlas {I : Type*} (W : Diagonal.Forms Y T I) (he : W.Extends)
    (hB : IsProperMap (graph B)) (hm : IsProperMap m) (hj : Continuous j)
    (hb : Continuous b) (hT : Continuous T) {d : ℝ}
    (hc : ∀ t : P, ‖c t‖ = |(planeEnd Y T t).det| ^ d) (hc' : Continuous c) :
    Atlas b c i (rep m j) (gauge m B) := by
  have hp : IsClosed (P : Set J) := by
    rw [show (P : Set J) = {x | p x = p 1} by ext x; simp [R₀.quotient]]
    exact isClosed_eq R₀.projection continuous_const
  refine ⟨hb,R₀.compact,hc',(hm.continuous.comp continuous_snd.inv).mul (hj.comp continuous_fst),
    hp,?_,?_,gauge_proper hB hm,fun _ ↦ size_one _ _,representative_bound R₀ M hB hj hT hc⟩
  · rw [cell_eq (b := b) R₀]
    exact Diagonal.open_range R₀ M W he hT
  · rintro _ ⟨s,t,rfl⟩
    obtain ⟨g,k,u,hu⟩ := Q.factor t
    exact ⟨s*⟨_,M.small u⟩,(k,g),by rw [hu,map_mul,Subgroup.coe_mul,mul_assoc]; rfl⟩

end Extension
end Compact
end BMSZ.Analysis.OpenCell
