import CombUnipotent.Analysis.CHHCone
import CombUnipotent.Analysis.CHHSymmetric

/-! # Separation on compact sets, with all matrix entries at once -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}

def Nonpositive (dg : Measure G) [dg.IsHaarMeasure] (L : DualTest D r) : Prop :=
  ∀ (f : Fin r → G → ℂ) (hf : Good f), (L (regular D dg hf hf)).re ≤ 0

theorem separate (dg : Measure G) [dg.IsHaarMeasure] (hD : Symmetric D)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (u : Fin r → Q)
    (h : matrix D τ hτ u u ∉ closure (Set.range (packet D dg))) :
    ∃ L : DualTest D r, Hermitian L ∧ Nonpositive dg L ∧
      0 < (L (matrix D τ hτ u u)).re := by
  obtain ⟨L,t,h₁,h₂⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_packet dg D (r := r)).closure isClosed_closure h
  have ht : 0 < t := by
    simpa using h₁ 0 (subset_closure (packet_zero dg D))
  change t < (L _).re at h₂
  have h₃ (P : Packet G r) : (L (packet D dg P)).re ≤ 0 := by
    by_contra! hp
    let a := t / (L (packet D dg P)).re
    have ha : 0 ≤ a := (div_pos ht hp).le
    have hc := h₁ _ (subset_closure (packet_smul dg D P ha))
    change (L (a • packet D dg P)).re < t at hc
    rw [L.map_smul_of_tower,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hc
    exact (lt_irrefl t) ((div_mul_cancel₀ t hp.ne').symm.trans_lt hc)
  refine ⟨symmetrize hD L,symmetrize_hermitian hD L,?_,?_⟩
  · intro f hf
    obtain ⟨P,hP⟩ := packet_single dg D hf
    rw [symmetrize_self]
    · rw [← hP]
      linarith [h₃ P]
    intro i j g k e
    change regCoeff dg (f i) (f j) g = star (regCoeff dg (f j) (f i) k)
    rw [← e]
    exact reg_star dg _
  · rw [symmetrize_self]
    · linarith
    intro i j g k e
    change coeff τ (u i) (u j) g = star (coeff τ (u j) (u i) k)
    rw [← e]
    exact coeff_star τ _ _ _

open scoped Pointwise in
theorem weak_of_test (dg : Measure G) [dg.IsHaarMeasure]
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (h : ∀ (D : Set G) [CompactSpace D] (r : ℕ) (L : DualTest D r),
      Hermitian L → Nonpositive dg L → ∀ u, (L (matrix D τ hτ u u)).re ≤ 0) :
    WeakRegular dg τ := by
  intro r u C hC ε hε
  let D := C ∪ C⁻¹
  have hD : Symmetric D := by
    rintro g (hg | hg)
    · exact Or.inr (show g⁻¹⁻¹ ∈ C by simpa)
    · exact Or.inl hg
  let := isCompact_iff_compactSpace.mp (hC.union hC.inv)
  have hu : matrix D τ hτ u u ∈ closure (Set.range (packet D dg)) := by
    by_contra h'
    obtain ⟨L,hL,hn,hp⟩ := separate dg hD hτ u h'
    exact (h D r L hL hn u).not_gt hp
  obtain ⟨_,⟨R,rfl⟩,hR⟩ := Metric.mem_closure_iff.mp hu ε hε
  rw [dist_comm,dist_eq_norm] at hR
  let M := packet D dg R - matrix D τ hτ u u
  refine ⟨R,fun i j g hg ↦ ?_⟩
  exact ((M i j).norm_coe_le_norm ⟨g,Or.inl hg⟩).trans
    ((norm_le_pi_norm (M i) j).trans ((norm_le_pi_norm M i).trans hR.le))

end BMSZ.Analysis.Positive.CHH
