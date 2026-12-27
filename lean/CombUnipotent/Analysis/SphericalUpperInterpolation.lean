import CombUnipotent.Analysis.SphericalUpperCell

/-!
# From the positive Mellin integral to the exponential rate

Choose the positive perturbation inversely proportional to 1 + mass.
The lower estimate for the inverse cocycle controls the cost of this
perturbation uniformly, including walls and rank zero.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Bruhat
open Real MeasureTheory RootDensity

def slope (R : Signature) := 1 + 2 * |R.kind.alpha * R.kind.nu R.dim|

variable {R : Signature}

theorem one_le_slope (R : Signature) : 1 ≤ slope R :=
  le_add_of_nonneg_right (by positivity)

def perturb (R : Signature) (t : Coord R.rank) :=
  (slope R * (1 + mass t))⁻¹

theorem perturb_pos (R : Signature) (t : Coord R.rank) : 0 < perturb R t :=
  inv_pos.mpr (mul_pos (zero_lt_one.trans_le (one_le_slope R))
    (add_pos_of_pos_of_nonneg one_pos (mass_nonneg t)))

theorem perturb_le (R : Signature) (t : Coord R.rank) : perturb R t ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_slope R) (le_add_of_nonneg_right (mass_nonneg t)))

theorem perturb_rho (R : Signature) (t : Coord R.rank) :
    2 * perturb R t * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t ≤ 1 := by
  have hp := zero_lt_one.trans_le (one_le_slope R)
  have hm := mass_nonneg t
  have hb := mul_nonneg R.kind.beta_pos.le (moment_nonneg t)
  rw [perturb, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  unfold rho slope
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (R.kind.alpha * R.kind.nu R.dim)) hm,
    abs_nonneg (R.kind.alpha * R.kind.nu R.dim)]

theorem interpolate {r u h ε : ℝ} (hu : 0 < u) (h₁ : exp r * u ≤ exp (-h))
    (h₂ : u ≤ exp h) (hε : 0 < ε) (hε' : ε ≤ 1) (hd : 2*ε*h ≤ 1) :
    exp r ^ 2 * u ≤ exp 1 * exp (-h) * exp (r + ε*r) := by
  have he : r + log u ≤ -h := exp_le_exp.mp (by rw [exp_add, exp_log hu]; exact h₁)
  have hf := (log_le_iff_le_exp hu).mpr h₂
  conv_lhs => rhs; rw [← exp_log hu]
  rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linear_combination (1-ε) * he + ε * hf + hd

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {S : Seed D E}
  {a : Coord R.rank → G}
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  {A : Adjoint B K R a ι m}

theorem cell_bound (P : A.PositiveRoots) (S : Seed D E)
    {t : Coord R.rank} (ht : t ∈ R.chamber) (x : G)
    (hx : A.flag (a t * x * (a t)⁻¹)) :
    D.weight x ^ 2 * D.weight ((D.κ x : G)*(a t)⁻¹) ≤
      exp 1 * exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) *
      S.sectionValue S.r (perturb R t) x := by
  have h₁ := Adjoint.cell_weight D P ht x hx
  have h₂ := A.inverse_weight D (D.κ x) ht
  rw [S.weight x] at h₁ ⊢
  exact interpolate (D.weight_pos _) h₁ h₂ (perturb_pos R t) (perturb_le R t) (perturb_rho R t)

variable [MeasurableSpace G] [BorelSpace G]

theorem mellin (ν : Measure G) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ K)
    (ps : List (Root S)) (hr : regular S.r ps) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (S.sectionValue S.r ε) (chain ν ps) ∧
      (∫ x, S.sectionValue S.r ε x ∂chain ν ps) ≤ C / ε ^ ps.length := by
  obtain ⟨C, hc, h⟩ := estimate ν hν ps S.r hr
  refine ⟨C, hc, fun ε he h₁ ↦ ?_⟩
  have hp : 0 ≤ᵐ[chain ν ps] S.sectionValue S.r ε :=
    ae_of_all _ fun _ ↦ (exp_pos _).le
  have hi : Integrable (S.sectionValue S.r ε) (chain ν ps) :=
    ⟨(S.section_cont _ _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      ((h ε he h₁).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  have hs := h ε he h₁
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hs

end BMSZ.Analysis.Positive.Bruhat
