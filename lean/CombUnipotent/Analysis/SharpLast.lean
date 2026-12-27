import CombUnipotent.Analysis.SharpCoefficient

/-! # Pointwise control of the absolute value of the joint vacuum integrand -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

def damping (S : ClassicalGroup) (W : ℝ) (g : S.G) :=
  exp (-S.sig.kind.alpha * W * mass (S.native.coord g))

structure Last (S : ClassicalGroup) (W : ℝ) (q : S.G → ℂ) : Prop where
  meas : Measurable q
  lower : ∀ g, damping S W g ≤ ‖q g‖
  upper : ∃ K : ℝ, 0 ≤ K ∧ ∀ g, ‖q g‖ ≤ K * damping S W g

theorem Last.vacuum (Q : DualPair U.native.defining S.native.defining C)
    (hU : U.sig.kind = S.sig.kind.dual) : Last S U.sig.dim (fun g ↦ C.vacuum (1,g)) := by
  have h' : S.sig.kind = U.sig.kind.dual := by
    rw [hU]
    cases S.sig.kind <;> rfl
  obtain ⟨K,hK,h⟩ := vacuum_bound Q h'
  refine ⟨((C.coeff_continuous _ _).comp (continuous_const.prodMk continuous_id)).measurable,
    fun g ↦ ?_,K,hK,fun g ↦ ?_⟩
  · exact (last_rate hU g).ge.trans (h _).1
  · exact (h _).2.trans_eq (congrArg (K * ·) (last_rate hU g))

theorem Last.real (S : ClassicalGroup) (W : ℝ) :
    Last S W (fun g ↦ (damping S W g : ℂ)) := by
  have he (g) : ‖(damping S W g : ℂ)‖ = damping S W g := by
    rw [Complex.norm_real,damping,Real.norm_of_nonneg (exp_pos _).le]
  refine ⟨?_,fun g ↦ (he g).ge,1,zero_le_one,fun g ↦ by rw [one_mul,he]⟩
  have := S.continuous
  unfold damping mass
  fun_prop

variable {μ W : ℝ} {f : A.G → ℂ} {q : S.G → ℂ}

/-- The scalar product tested on vacuum vectors in both oscillators. -/
def integrand (B : Oscillator (S.G × A.G) l) (f : A.G → ℂ) (q : S.G → ℂ)
    (z : S.G × A.G) := B.vacuum z * f z.2 * q z.1

theorem integrand_measurable (B : Oscillator (S.G × A.G) l) (hf : Measurable f)
    (hq : Measurable q) : Measurable (integrand B f q) :=
  ((B.coeff_continuous _ _).measurable.mul (hf.comp measurable_snd)).mul (hq.comp measurable_fst)

include P h in
theorem joint_necessary (hF : Attains A μ f) (hQ : Last S W q)
    (hi : Integrable (integrand B f q) (S.dg.prod A.dg)) :
    Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (ActualMargins.first S.sig A.sig μ) (last S.sig A.sig W) := by
  obtain ⟨ε,K,hε,hK,hf⟩ := hF
  obtain ⟨_,_,hB⟩ := vacuum_bound P h
  refine local_lower h hε hi K fun z _ hz ↦ ?_
  change oscillator S A z * reference A μ z.2 * damping S W z.1 ≤ _
  rw [integrand,norm_mul,norm_mul]
  have hlo := mul_le_mul (hB z).1 (hf _ hz) (exp_pos _).le (norm_nonneg _)
  exact (mul_le_mul hlo (hQ.lower _) (exp_pos _).le
    (mul_nonneg (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)))).trans_eq (by ring)

end BMSZ.Analysis.Sharp
