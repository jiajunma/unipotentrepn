import CombUnipotent.Analysis.VacuumCartan
import CombUnipotent.Analysis.LiftGrowth
import CombUnipotent.Analysis.Double

/-!
# A spherical principal series at the overconvergence boundary in §10

The positive compact-picture kernel is the product of the square root
of the parabolic modulus and the character of the Levi component.
We use the compact-picture formula and the two singular value bounds
for the inverse of the Cartan representative as input.
-/

noncomputable section
namespace BMSZ.Analysis.Principal
open MeasureTheory Real RootDensity

def source : Signature := ⟨.Dstar,3,3,by simp [Valid]⟩
def middle : Signature := ⟨.Cstar,4,4,by simp [Valid]⟩
def target : Signature := ⟨.Dstar,5,5,by simp [Valid]⟩
def ambient : Signature := ⟨.Dstar,8,8,by simp [Valid]⟩
def remainder : Signature := ⟨.Dstar,2,2,by simp [Valid]⟩

/-- The actual signatures in (7.20) and §§10.1–10.2. -/
theorem signatures :
    source.kind = middle.kind.dual ∧ target.kind = source.kind ∧
    ambient.kind = source.kind ∧ remainder.kind = source.kind ∧
    ambient.p = source.q + target.p ∧ ambient.q = source.p + target.q ∧
    target.p = source.p + remainder.p ∧ target.q = source.q + remainder.q ∧
    ambient.p = middle.dim ∧ ambient.q = middle.dim ∧
    source.rank = 1 ∧ source.zeroWeights = 2 ∧ middle.rank = 2 ∧ middle.zeroWeights = 0 := by
  decide

/-- The hypothesis of Theorem 10.2 is strict. The corrected output
exponent meets the convergence test and equals the overconvergence threshold. -/
theorem parameters :
    let N := (middle.dim : ℝ)
    let N' := (source.dim : ℝ)
    let N'' := (target.dim : ℝ)
    let ν := middle.kind.nu N
    let ν' := source.kind.nu N'
    let μ := (-2 : ℝ)
    let κ := middle.kind.p₀ N N'
    let D := μ + N - ν'
    let E := N' + N'' - 2*ν
    let η := N' - ν - loss middle.kind.delta D
    N = 8 ∧ N' = 6 ∧ N'' = 10 ∧ N' + N'' = middle.kind.doubled N ∧
      κ = 2 ∧ 2*κ = remainder.dim ∧ ν = 7 ∧ ν' = 3 ∧ -κ-1 < μ ∧
      ν' + source.kind.extra - N < μ ∧ D = 3 ∧ E = 2 ∧ middle.kind.delta < D+E ∧
      η = -2 ∧ ν - N'' < η ∧ ν + middle.kind.extra - N'' = η := by
  norm_num [source,middle,target,remainder,Signature.dim,Kind.nu,Kind.delta,Kind.mult,
    Kind.doubled,Kind.p₀,Kind.extra,loss]

variable {K : Type*} [MeasurableSpace K] {dk : Measure K}

/-- If ka = m a_h n k', the inverse scales the norm of a unit vector of
the isotropic quaternionic line by exp(-h). -/
structure Projection (dk : Measure K) where
  height : Coord 1 → K → ℝ
  measurable : ∀ r, Measurable (height r)
  inverse : ∀ r k, exp (-|r 0|) ≤ exp (-height r k) ∧ exp (-height r k) ≤ exp |r 0|

namespace Projection
variable (P : Projection dk)

theorem range (r : Coord 1) (k : K) :
    -|r 0| ≤ P.height r k ∧ P.height r k ≤ |r 0| := by
  obtain ⟨h,h'⟩ := P.inverse r k
  rw [exp_le_exp] at h h'
  constructor <;> linarith

def weight (r : Coord 1) (k : K) :=
  exp (3 * P.height r k) * exp (-2 * P.height r k)

theorem weight_eq (r : Coord 1) (k : K) : P.weight r k = exp (P.height r k) := by
  rw [weight,← exp_add]
  ring_nf

def phi (r : Coord 1) := ∫ k, P.weight r k ∂dk
def xi (r : Coord 1) := ∫ k, exp (3 * P.height r k) ∂dk

variable [IsProbabilityMeasure dk]

theorem integrable (r : Coord 1) : Integrable (P.weight r) dk := by
  refine (integrable_const (μ := dk) (exp |r 0|)).mono'
    (by simp_rw [show P.weight r = fun k ↦ exp (P.height r k) from funext (P.weight_eq r)]
        exact (P.measurable r).exp.aestronglyMeasurable) ?_
  filter_upwards with k
  rw [P.weight_eq,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (P.range r k).2

theorem lower (r : Coord 1) : exp (-|r 0|) ≤ P.phi r := by
  have h := integral_mono (integrable_const (μ := dk) (exp (-|r 0|))) (P.integrable r)
    (fun k ↦ (exp_le_exp.mpr (P.range r k).1).trans_eq (P.weight_eq r k).symm)
  simpa [phi] using h

theorem upper (r : Coord 1) : P.phi r ≤ exp (2*|r 0|) * P.xi r := by
  have hi : Integrable (fun k ↦ exp (3*P.height r k)) dk := by
    refine (integrable_const (μ := dk) (exp (3*|r 0|))).mono'
      ((measurable_const.mul (P.measurable r)).exp.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (P.range r k).2 (by norm_num)
  rw [phi,xi,← integral_const_mul]
  refine integral_mono (P.integrable r) (hi.const_mul _) (fun k ↦ ?_)
  rw [P.weight_eq,← exp_add,exp_le_exp]
  linarith [(P.range r k).1]

/-- The source satisfies Definition 6.5 with exponent minus two. -/
theorem bounded (h : HC (2/2) 4 3 P.xi) : IsBounded 2 (-2) P.xi P.phi := by
  refine (isBounded_iff (by norm_num) h).mpr ⟨h.C,h.k,h.hC,fun r ↦ ?_⟩
  refine (P.upper r).trans ((mul_le_mul_of_nonneg_left (h.upper r) (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm,← exp_add,growth,RankOne.mass_one]
  ring_nf

/-- The two compact supremum norms give the same majorant for all vectors. -/
theorem coefficient (r : Coord 1) (f g : K → ℂ)
    {p q : ℝ} (hp : ∀ k, ‖f k‖ ≤ p) (hq : ∀ k, ‖g k‖ ≤ q) :
    ‖∫ k, (P.weight r k : ℂ) * f k * g k ∂dk‖ ≤ p*q*P.phi r := by
  rw [phi,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((P.integrable r).const_mul _) ?_
  filter_upwards with k
  rw [norm_mul,norm_mul,Complex.norm_real,P.weight_eq,Real.norm_of_nonneg (exp_pos _).le,
    mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hp k) (hq k) (norm_nonneg _) ((norm_nonneg _).trans (hp k))) (exp_pos _).le

/-- The compact-picture matrix coefficient formula, allowing the two compact
arguments to depend on the group element. -/
theorem compact_bound {H E U : Type*} [AddCommGroup E] [AddCommGroup U]
    [Module ℂ E] [Module ℂ U] {A : H → Pairing E U} {p : Seminorm ℂ E} {q : Seminorm ℂ U}
    {coord : H → Coord 1}
    (h : ∀ y x u, ∃ f g : K → ℂ, (∀ k, ‖f k‖ ≤ p x) ∧ (∀ k, ‖g k‖ ≤ q u) ∧
      A y x u = ∫ k, (P.weight (coord y) k : ℂ) * f k * g k ∂dk) :
    CoeffBound A p q (P.phi ∘ coord) := by
  intro y x u
  obtain ⟨f,g,hf,hg,hfg⟩ := h y x u
  rw [hfg]
  exact P.coefficient _ _ _ hf hg

omit [IsProbabilityMeasure dk] in
theorem spherical (r : Coord 1) :
    (∫ k, (P.weight r k : ℂ) * 1 * 1 ∂dk) = (P.phi r : ℂ) := by
  simp [phi,integral_complex_ofReal]

end Projection
end BMSZ.Analysis.Principal
