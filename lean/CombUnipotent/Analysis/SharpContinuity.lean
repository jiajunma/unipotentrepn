import CombUnipotent.Analysis.SharpCoefficientRange
import CombUnipotent.Analysis.IntegralFockIndependent

/-!
# Uniform domination on compact sets and joint continuity in Proposition 7.4

All four Schwartz vectors and the target group element vary simultaneously.
Only the scalar input is fixed. A single vacuum integral controls this family.
-/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory Filter Topology
open SectionTen.InductionStep Symplectic Heisenberg
open scoped Classical

variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {f : A.G → ℂ}

/-- Target element followed by the two pairs of Schwartz vectors. -/
abbrev Parameters (U : ClassicalGroup) (l m : ℕ) :=
  U.G × Model l × Model l × Model m × Model m

def varyingProduct (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (f : A.G → ℂ) (p : Parameters U l m) : S.G × A.G → ℂ :=
  coefficientProduct B C p.1 f p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem varying_measurable (hf : Measurable f) (p : Parameters U l m) :
    Measurable (varyingProduct B C f p) := by
  have hc : Measurable (fun z : S.G × A.G ↦ C.coeff (p.1,z.1) p.2.2.2.1 p.2.2.2.2) :=
    ((C.coeff_continuous _ _).comp (continuous_const.prodMk continuous_fst)).measurable
  exact ((B.coeff_continuous _ _).measurable.mul (hf.comp measurable_snd)).mul hc

theorem varying_continuous (z : S.G × A.G) :
    Continuous fun p : Parameters U l m ↦ varyingProduct B C f p z := by
  have : LocallyCompactSpace U.G := U.native.localG
  have : LocallyCompactSpace S.G := S.native.localG
  have hb : Continuous fun p : Parameters U l m ↦ B.coeff z p.2.1 p.2.2.1 := by
    simp only [Oscillator.coeff, Implementer.coeff_apply, pairing_wave]
    exact (wave_cont.comp (bar.continuous.comp (by fun_prop))).inner
      (wave_cont.comp ((B.atPoint z).op.continuous.comp (by fun_prop)))
  have hc : Continuous fun p : Parameters U l m ↦ C.coeff (p.1,z.1) p.2.2.2.1 p.2.2.2.2 := by
    simp only [Oscillator.coeff, Implementer.coeff_apply, pairing_wave]
    exact (wave_cont.comp (bar.continuous.comp (by fun_prop))).inner
      (wave_cont.comp (C.joint_strong.comp ((by fun_prop : Continuous fun p : Parameters U l m ↦
        p.2.2.2.1).prodMk (continuous_fst.prodMk continuous_const))))
  exact (hb.mul continuous_const).mul hc

variable (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual) (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual)

include P h Q hU in
/-- The factor multiplying the modulus of the vacuum product is continuous. -/
theorem continuous_majorant (f : A.G → ℂ) :
    ∃ k : Parameters U l m → ℝ, Continuous k ∧ ∀ p z,
      ‖varyingProduct B C f p z‖ ≤ k p * ‖integrand B f (fun g ↦ C.vacuum (1,g)) z‖ := by
  have : LocallyCompactSpace U.G := U.native.localG
  have : LocallyCompactSpace S.G := S.native.localG
  have h' : S.sig.kind = U.sig.kind.dual := by
    rw [hU]
    cases S.sig.kind <;> rfl
  obtain ⟨a,b,ha,hb,hB,hB₀⟩ := P.estimate h
  obtain ⟨c,d,hc,hd,hC,hC₀⟩ := Q.estimate h'
  let moved (p : Parameters U l m) := C.move.left p.1 p.2.2.2.1
  have hmove : Continuous moved :=
    C.joint_strong.comp ((by fun_prop : Continuous fun p : Parameters U l m ↦ p.2.2.2.1).prodMk
      (continuous_fst.prodMk continuous_const))
  refine ⟨fun p ↦ (a p.2.1 * b p.2.2.1) * (c (moved p) * d p.2.2.2.2), ?_, fun p z ↦ ?_⟩
  · exact ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))).mul
      ((hc.comp hmove).mul (hd.comp (by fun_prop)))
  simp only [varyingProduct, coefficientProduct, integrand, norm_mul]
  rw [C.move.first]
  have hu := mul_nonneg (apply_nonneg a p.2.1) (apply_nonneg b p.2.2.1)
  have hv := mul_nonneg (apply_nonneg c (moved p)) (apply_nonneg d p.2.2.2.2)
  have h₁ := (hB z p.2.1 p.2.2.1).trans (mul_le_mul_of_nonneg_left (hB₀ z) hu)
  have h₂ := (hC (1,z.1) (moved p) p.2.2.2.2).trans
    (mul_le_mul_of_nonneg_left (hC₀ (1,z.1)) hv)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (f z.2))) h₂
    (norm_nonneg _) (mul_nonneg (mul_nonneg hu (norm_nonneg _)) (norm_nonneg _))).trans_eq ?_
  ring

/-- A single integrable majorant on every compact parameter set. -/
def CompactDominated (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (f : A.G → ℂ) : Prop :=
  ∀ K : Set (Parameters U l m), IsCompact K →
    ∃ b : S.G × A.G → ℝ, Integrable b (S.dg.prod A.dg) ∧
      ∀ p ∈ K, ∀ z, ‖varyingProduct B C f p z‖ ≤ b z

include P h Q hU in
theorem compact_dominated_iff (hf : Measurable f) :
    CompactDominated B C f ↔
      Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) := by
  constructor
  · intro hK
    apply (all_vectors_vacuum_iff P h Q hU 1 hf).mp
    intro x y v w
    let p : Parameters U l m := (1,x,y,v,w)
    obtain ⟨b,hb,hu⟩ := hK {p} isCompact_singleton
    exact hb.mono' (varying_measurable (B := B) (C := C) hf p).aestronglyMeasurable
      (Eventually.of_forall (hu p (Set.mem_singleton p)))
  · intro hi K hK
    obtain ⟨k,hk,hu⟩ := continuous_majorant P h Q hU f
    obtain ⟨R,hR⟩ := hK.bddAbove_image hk.continuousOn
    refine ⟨_,hi.norm.const_mul R,fun p hp z ↦ (hu p z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (hR ⟨p,hp,rfl⟩) (norm_nonneg _)

include P h Q hU in
theorem continuous_integral_of_vacuum (hf : Measurable f)
    (hi : Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (ψ : ℂ → V) (hψ : Continuous ψ) (hψ' : ∀ z, ‖ψ z‖ ≤ ‖z‖) :
    Continuous fun p : Parameters U l m ↦ ∫ z, ψ (varyingProduct B C f p z) ∂(S.dg.prod A.dg) := by
  obtain ⟨k,hk,hu⟩ := continuous_majorant P h Q hU f
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  refine continuousAt_of_dominated (F := fun q z ↦ ψ (varyingProduct B C f q z))
    (Eventually.of_forall fun q ↦ ?_) ?_ (hi.norm.const_mul (k p + 1))
    (Eventually.of_forall fun z ↦ (hψ.comp (varying_continuous z)).continuousAt)
  · exact hψ.comp_aestronglyMeasurable (varying_measurable hf q).aestronglyMeasurable
  · filter_upwards [hk.continuousAt.eventually (gt_mem_nhds (lt_add_one (k p)))] with q hq
    refine Eventually.of_forall fun z ↦ (hψ' _).trans ((hu q z).trans ?_)
    exact mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)

/-- Expanded statement with both the integral and the integral of the modulus. -/
def continuitySpec (S A U : ClassicalGroup) (l m : ℕ) (B : Oscillator (S.G × A.G) l)
    (C : Oscillator (U.G × S.G) m) (f : A.G → ℂ) : Prop :=
  DualPair S.native.defining A.native.defining B → A.sig.kind = S.sig.kind.dual →
  DualPair U.native.defining S.native.defining C → U.sig.kind = S.sig.kind.dual →
  Measurable f →
  Integrable (fun z : S.G × A.G ↦ B.vacuum z * f z.2 * C.vacuum (1,z.1)) (S.dg.prod A.dg) →
    let F (p : U.G × Model l × Model l × Model m × Model m) (z : S.G × A.G) :=
      B.coeff z p.2.1 p.2.2.1 * f z.2 * C.coeff (p.1,z.1) p.2.2.2.1 p.2.2.2.2
    (Continuous fun p ↦ ∫ z, F p z ∂(S.dg.prod A.dg)) ∧
      Continuous fun p ↦ ∫ z, ‖F p z‖ ∂(S.dg.prod A.dg)

include P h Q hU in
/-- The complex integral and absolute integral vary jointly in all five parameters. -/
theorem joint_continuity (hf : Measurable f)
    (hi : Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg)) :
    (Continuous fun p ↦ ∫ z, varyingProduct B C f p z ∂(S.dg.prod A.dg)) ∧
      Continuous fun p ↦ ∫ z, ‖varyingProduct B C f p z‖ ∂(S.dg.prod A.dg) := by
  refine ⟨continuous_integral_of_vacuum P h Q hU hf hi id continuous_id (fun _ ↦ le_rfl), ?_⟩
  exact continuous_integral_of_vacuum P h Q hU hf hi (fun z ↦ ‖z‖) continuous_norm
    (fun z ↦ (Real.norm_of_nonneg (norm_nonneg z)).le)

end BMSZ.Analysis.Sharp
