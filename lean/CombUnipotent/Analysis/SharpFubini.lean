import CombUnipotent.Analysis.SharpLast

/-! # The exact Fubini test for vacuum vectors and coefficients attaining the exponent -/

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

variable {μ W : ℝ} {f : A.G → ℂ} {q : S.G → ℂ}

include P h in
theorem joint_sufficient (hF : Upper A μ f) (hf : Measurable f) (hQ : Last S W q)
    (hm : Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (ActualMargins.first S.sig A.sig μ) (last S.sig A.sig W)) :
    Integrable (integrand B f q) (S.dg.prod A.dg) := by
  obtain ⟨D,k,hD,hf'⟩ := hF
  obtain ⟨K,hK,hB⟩ := vacuum_bound P h
  obtain ⟨L,hL,hC⟩ := hQ.upper
  have hi := (classical_profile S A h μ W 0 k).mpr hm
  apply (hi.const_mul (K*D*L)).mono' (integrand_measurable B hf hQ.meas).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [integrand,norm_mul,norm_mul]
  have h₁ := mul_le_mul (hB z).2 (hf' z.2) (norm_nonneg _) ((norm_nonneg _).trans (hB z).2)
  refine (mul_le_mul h₁ (hC z.1) (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h₁)).trans_eq ?_
  change _ = K*D*L * (poly 0 (S.native.coord z.1) * poly k (A.native.coord z.2) *
    (oscillator S A z * reference A μ z.2 * damping S W z.1))
  rw [show poly 0 (S.native.coord z.1) = 1 by simp [poly]]
  ring

include P h in
theorem joint_iff (hu : Upper A μ f) (hl : Attains A μ f) (hf : Measurable f) (hQ : Last S W q) :
    Integrable (integrand B f q) (S.dg.prod A.dg) ↔
    Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (ActualMargins.first S.sig A.sig μ) (last S.sig A.sig W) :=
  ⟨joint_necessary P h hl hQ,joint_sufficient P h hu hf hQ⟩

include P h in
theorem vacuum_iff (Q : DualPair U.native.defining S.native.defining C)
    (hU : U.sig.kind = S.sig.kind.dual) (hu : Upper A μ f)
    (hl : Attains A μ f) (hf : Measurable f) :
    Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) ↔
    Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (ActualMargins.first S.sig A.sig μ) (ActualMargins.second S.sig A.sig U.sig) :=
  joint_iff P h hu hl hf (Last.vacuum Q hU)

include P h in
theorem trivial_iff (Q : DualPair U.native.defining S.native.defining C)
    (hU : U.sig.kind = S.sig.kind.dual) :
    Integrable (integrand B (fun _ ↦ 1) (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) ↔
    Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (ActualMargins.first S.sig A.sig (-(A.sig.kind.nu A.sig.dim)))
      (ActualMargins.second S.sig A.sig U.sig) :=
  vacuum_iff P h Q hU (trivial A).1 (trivial A).2 measurable_const

end BMSZ.Analysis.Sharp
