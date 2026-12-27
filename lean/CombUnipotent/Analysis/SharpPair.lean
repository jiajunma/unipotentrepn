import CombUnipotent.Analysis.SharpTrivial

/-! # Pairing two upper bounds on the same group -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical


open SectionTen.InductionStep
variable {A : ClassicalGroup} {μ η : ℝ} {φ f : A.G → ℂ}

theorem Upper.pair {Y : Type*} [NormedAddCommGroup Y] {y : A.G → Y}
    (h : Upper A μ φ) (h' : Upper A η f) (hw : 0 < μ + η)
    (hy : AEStronglyMeasurable y A.dg)
    (hb : ∀ g, ‖y g‖ ≤ ‖φ g‖ * ‖f g‖) : Integrable y A.dg := by
  obtain ⟨K,k,hk,hφ⟩ := h
  obtain ⟨M,m,hm,hf⟩ := h'
  let L := A.native.haar A.dg
  let J := A.sig.restrictedDensity L.subset L.pos
  have hd := mul_pos A.sig.kind.alpha_pos hw
  apply L.cartan.decay J.nonneg y hy hd (mul_nonneg hk hm) (k+m)
    (fun t ↦ growth A.sig.kind.alpha A.sig.kind.beta (A.sig.kind.nu A.sig.dim) μ t +
      growth A.sig.kind.alpha A.sig.kind.beta (A.sig.kind.nu A.sig.dim) η t)
    (by unfold growth rho mass moment; fun_prop) _ J.C
  · intro t
    refine (mul_le_mul_of_nonneg_left (J.upper t) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold growth; linarith)) J.pos.le
  · intro g
    refine (hb g).trans ((mul_le_mul (hφ g) (hf g) (norm_nonneg _) ((norm_nonneg _).trans
      (hφ g))).trans_eq ?_)
    rw [show L.cartan.coord = A.native.coord from rfl]
    unfold reference poly
    rw [exp_add,pow_add]
    ring

def weight (A : ClassicalGroup) (μ : ℝ) (g : A.G) : ℂ := reference A μ g

theorem weight_measurable (A : ClassicalGroup) (μ : ℝ) : Measurable (weight A μ) := by
  have := A.continuous
  unfold weight reference growth rho moment mass
  fun_prop

theorem norm_weight (A : ClassicalGroup) (μ : ℝ) (g) :
    ‖weight A μ g‖ = reference A μ g := by
  rw [weight,Complex.norm_real,reference,Real.norm_of_nonneg (exp_pos _).le]

theorem weight_bounds (A : ClassicalGroup) (μ : ℝ) :
    Upper A μ (weight A μ) ∧ Attains A μ (weight A μ) :=
  ⟨⟨1,0,zero_le_one,fun g ↦ by simp [poly,norm_weight]⟩,
   ⟨1,1,zero_lt_one,zero_le_one,fun g _ ↦ by simp [norm_weight]⟩⟩

end BMSZ.Analysis.Sharp
