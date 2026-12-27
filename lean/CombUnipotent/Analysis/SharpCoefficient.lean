import CombUnipotent.Analysis.SharpRestriction
import CombUnipotent.Analysis.SharpVacuum

/-! # Matrix coefficients attaining the first-ray exponent -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep QuotientDual
variable {A : ClassicalGroup} {μ : ℝ} {f : A.G → ℂ}

def reference (A : ClassicalGroup) (μ : ℝ) (g : A.G) :=
  exp (growth A.sig.kind.alpha A.sig.kind.beta (A.sig.kind.nu A.sig.dim) μ (A.native.coord g))

def Upper (A : ClassicalGroup) (μ : ℝ) (f : A.G → ℂ) :=
  ∃ K : ℝ, ∃ k : ℕ, 0 ≤ K ∧ ∀ g,
    ‖f g‖ ≤ K * poly k (A.native.coord g) * reference A μ g

/-- Only the first Cartan coordinate is unrestricted in this test. -/
def Attains (A : ClassicalGroup) (μ : ℝ) (f : A.G → ℂ) :=
  ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ g, moment (A.native.coord g) < ε →
    reference A μ g ≤ K * ‖f g‖

theorem attains_of_lower {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hl : ∀ g, moment (A.native.coord g) < ε →
      exp (-A.sig.kind.alpha * (μ + A.sig.kind.nu A.sig.dim) * mass (A.native.coord g)) ≤ K * ‖f g‖) :
    Attains A μ f := by
  refine ⟨ε,exp (A.sig.kind.beta * ε) * K,hε,mul_nonneg (exp_pos _).le hK,fun g hg ↦ ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl g hg) (exp_pos _).le)
  rw [reference,← exp_add]
  apply exp_le_exp.mpr
  unfold growth rho
  linarith [mul_le_mul_of_nonneg_left hg.le A.sig.kind.beta_pos.le]

theorem trivial (A : ClassicalGroup) :
    Upper A (-(A.sig.kind.nu A.sig.dim)) (fun _ ↦ 1) ∧
    Attains A (-(A.sig.kind.nu A.sig.dim)) (fun _ ↦ 1) := by
  constructor
  · refine ⟨1,0,zero_le_one,fun g ↦ ?_⟩
    simp only [norm_one,poly,pow_zero,one_mul,reference,Real.one_le_exp_iff]
    unfold growth rho
    linarith [mul_nonneg A.sig.kind.beta_pos.le (moment_nonneg (A.native.coord g))]
  · exact attains_of_lower zero_lt_one zero_le_one (fun g _ ↦ by simp)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : A.G → V →L[ℂ] V} {J : Pairing V W}

theorem upper_of_bounded
    (h : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) (x : V) (y : W) :
    Upper A μ (fun g ↦ J (π g x) y) := by
  obtain ⟨Φ,p,q,_,hΦ,_,_,hc⟩ := h
  obtain ⟨F,hF,hf⟩ := (RadialPolynomial.definition_6_5 A.native.geometry
    (fun t ↦ (A.native.hc.pos t).le) Φ).mp hΦ
  have hm : 0 ≤ A.sig.kind.mult := by
    have h := A.sig.kind.alpha_pos
    unfold Kind.alpha at h
    linarith
  obtain ⟨K,k,hK,hu⟩ := (isBounded_iff hm A.native.hc).mp hF
  have hh := mul_nonneg (apply_nonneg p x) (apply_nonneg q y)
  refine ⟨p x * q y * K,k,mul_nonneg hh hK.le,fun g ↦ ?_⟩
  exact (hc g x y).trans ((mul_le_mul_of_nonneg_left ((hf g).trans (hu _)) hh).trans_eq
    (by unfold reference Kind.alpha; ring))

end BMSZ.Analysis.Sharp
