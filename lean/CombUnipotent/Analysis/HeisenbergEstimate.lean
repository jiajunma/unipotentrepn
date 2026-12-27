import CombUnipotent.Analysis.HeisenbergProduct

/-!
# A two-sided test for the corrected Lemma 6.8

The lower bound uses a single pair of Gaussian vectors. It therefore
detects every pointwise majorant that can hold uniformly with seminorms.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}
open Implementer

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Type*} [TopologicalSpace K]
  {n m c z z' : ℕ} {t : G → Coord n} {r : G → Coord m}
  {A : Oscillator G l}

namespace Oscillator

def rate (c z z' : ℕ) (t : Coord n) (r : Coord m) :=
  exp (joint (c/2) (c^2) (2*c*n+z : ℕ) (2*c*m+z' : ℕ) t r)

theorem vacuum_lower (D : CartanFrames K A c z z' t r) (g : G) :
    rate c z z' (t g) (r g) ≤ ‖A.vacuum g‖ := by
  let F := (D.frames g).some
  obtain ⟨ζ,hζ,h⟩ := D.value g
  rw [h.abs hζ,← Vacuum.spectral_product F.pair F.sa F.sb.dual]
  have hs := F.pair.weightSum_dim F.sa F.sb.dual
  simp only [Fintype.card_fin] at hs
  rw [rate,← weightSum_joint,← hs,← Finset.sum_neg_distrib,
    Finset.sum_div,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) ?_
  intro i _
  rw [RankOne.overlap_eq]
  have hb := (log_cosh_bounds (F.w i)).2
  rw [abs_of_nonneg (F.pair.nonneg i)] at hb
  exact exp_le_exp.mpr (by linarith)

variable [CompactSpace K]

/-- The full estimate in the compact and Heisenberg model. -/
theorem lemma_6_8 (D : CartanFrames K A c z z' t r) :
    ∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q (fun g ↦ rate c z z' (t g) (r g)) ∧
      ∀ g, rate c z z' (t g) (r g) ≤ ‖A.vacuum g‖ := by
  obtain ⟨p,q,hp,hq,h⟩ := oscillator_coeffBound D.chart.op D.chart.cont D.chart.u D.chart.v
  exact ⟨p,q,hp,hq,h _ _ _ D.chart.model,vacuum_lower D⟩

/-- An exact envelope criterion. Arbitrary positive or zero functions are allowed. -/
theorem bound_iff (D : CartanFrames K A c z z' t r) (b : G → ℝ) :
    (∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q b) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, rate c z z' (t g) (r g) ≤ C * b g := by
  constructor
  · rintro ⟨p,q,_,_,h⟩
    exact ⟨p (Vacuum.vector l) * q (Vacuum.vector l), by positivity, fun g ↦
      (vacuum_lower D g).trans (h g _ _)⟩
  · rintro ⟨C,hC,h⟩
    obtain ⟨p,q,hp,hq,hb,_⟩ := lemma_6_8 D
    let a : NNReal := ⟨C,hC⟩
    refine ⟨a • p,q,?_,hq,fun g u v ↦ ?_⟩
    · exact continuous_const.mul hp
    · exact (hb g u v).trans ((mul_le_mul_of_nonneg_left (h g)
        (mul_nonneg (apply_nonneg p _) (apply_nonneg q _))).trans_eq
          (show p u * q v * (C*b g) = C * p u * q v * b g by ring))

end Oscillator
end BMSZ.Analysis.Heisenberg
