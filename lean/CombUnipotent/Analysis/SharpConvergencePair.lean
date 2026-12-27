import CombUnipotent.Analysis.SharpAmbient

/-! # The exact convergence-pair test with both exponents allowed to vary -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg Two QuotientDual
open Heisenberg.TensorIdentification ActualMargins
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable {p q : Seminorm ℂ (CompletedTensor ℂ (Model n))} {c η : ℝ}
  (I : MatrixIntegral S.dg (coefficients (unitRep S) (LinearMap.mul ℂ ℂ))
    (fun g ↦ d.ambient.coeff (1,g)) p q c)

variable (z : d.Phases) (he : 0 < second S.sig A.sig U.sig)
  (hv : R.sig.p = R.sig.q ∨ ¬ unitaryGrade S.sig.kind)
  (hs : 0 < S.sig.rank) (ht : 0 < A.sig.rank)

variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {μ : ℝ} {π : A.G → E →L[ℂ] E} {J : Pairing E V}

include z he hv in
theorem pair_forces_integrable (x : E) (y : V) (hm : Measurable fun g ↦ J (π g x) y)
    (hp : ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form)) :
    Integrable (integrand d.first (fun g ↦ J (π g x) y) (fun g ↦ d.second.vacuum (1,g)))
      (S.dg.prod A.dg) := by
  obtain ⟨α,β,hn,hα,hβ⟩ := hp
  rw [← Kind.dual_mult S.sig.kind,← d.src] at hα
  rw [← reverse_mult d] at hβ
  obtain ⟨X,hX⟩ := tensor_of_middle d z he
  exact test_reverse d.D' d.tgt (reverse_slice_integrable d X hX I)
    (fun t ↦ ((reverse_phase d z hv).absolute_eq t).le) (reverse_restrict d X hX I hβ)
    hm (upper_of_bounded hα x y) (by linarith)

include he in
theorem pair_of_margin
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hd : 0 < first S.sig A.sig μ)
    (hj : S.sig.kind.delta < first S.sig A.sig μ + second S.sig A.sig U.sig) :
    ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) := by
  refine ⟨μ,ambientOrder S.sig A.sig U.sig,?_,?_,?_⟩
  · have hl : loss S.sig.kind.delta (second S.sig A.sig U.sig) < first S.sig A.sig μ :=
      max_lt (sub_lt_iff_lt_add.mpr hj) hd
    unfold first at hl
    unfold ambientOrder reverseOrder
    linarith
  · rwa [d.src,Kind.dual_mult] at hb
  · rw [← reverse_mult d]
    exact ambient_bound d I he

include z he hv hs ht

theorem pair_iff
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (x : E) (y : V) (hm : Measurable fun g ↦ J (π g x) y)
    (ha : Attains A μ (fun g ↦ J (π g x) y)) :
    ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) ↔
    0 < first S.sig A.sig μ ∧
      S.sig.kind.delta < first S.sig A.sig μ + second S.sig A.sig U.sig := by
  refine ⟨fun hp ↦ ?_,fun ⟨hd,hj⟩ ↦ pair_of_margin d I he hb hd hj⟩
  have hI := pair_forces_integrable d I z he hv x y hm hp
  obtain ⟨hd,_,hj⟩ := (both hs ht).mp
    (joint_necessary d.D d.src ha (Last.vacuum d.D' d.tgt) hI)
  exact ⟨hd,hj⟩

theorem lemma_7_11_pair_iff {κ : ℕ} (e : Split S.sig A.sig U.sig κ)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (x : E) (y : V) (hm : Measurable fun g ↦ J (π g x) y)
    (ha : Attains A μ (fun g ↦ J (π g x) y)) :
    ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) ↔
    -(κ:ℝ)-1 < μ := by
  refine ⟨fun hp ↦ ?_,fun hu ↦ ?_⟩
  · exact (split_iff d.D d.src d.D' d.tgt hs ht e (upper_of_bounded hb x y) ha hm).mp
      (pair_forces_integrable d I z he hv x y hm hp)
  · obtain ⟨hd,_,hj,_⟩ := e.theorem_7_12 hu
    exact pair_of_margin d I he hb hd hj

end BMSZ.Analysis.Sharp
