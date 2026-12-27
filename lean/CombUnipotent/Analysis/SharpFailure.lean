import CombUnipotent.Analysis.SharpConvergencePair
import CombUnipotent.Analysis.SharpSecond

/-! # The two failed bullets in Proposition 7.4 for arbitrary signatures -/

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

theorem fourth_failure (z : d.Phases) (hv : R.sig.p = R.sig.q ∨ ¬ unitaryGrade S.sig.kind)
    (hf : PrintedFailure d.first d.second) :
    ∃ p q c, ∃ I : MatrixIntegral S.dg (coefficients (unitRep S) (LinearMap.mul ℂ ℂ))
        (fun g ↦ d.ambient.coeff (1,g)) p q c,
      0 < c ∧ Projects d.ambient I (unitRep S) ∧
      QuotientDual.Paired ((Symplectic.target d.ambient).onQuotient I)
        ((Symplectic.target d.ambient).onRight I) (Pairing.reduce I.form) ∧
      IsGreatest {η | Bounded R.native.geometry R.sig.kind.mult η R.native.profile
        ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form)}
        (A.sig.kind.nu A.sig.dim - U.sig.dim) ∧
      ¬ ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile (unitRep A) (LinearMap.mul ℂ ℂ)
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨hs,ht,hE⟩ := (printed_failure_iff d.D d.src d.D' d.tgt).mp hf
  obtain ⟨hk,he,hd⟩ := (exceptional d.src).mp hE
  have hδ : S.sig.kind.delta = 4 := by
    rcases hk with hk|hk <;> norm_num [Kind.delta,Kind.mult,hk]
  obtain ⟨p,q,c,I,hc,hp,hq,_⟩ := ambient_integral d hf.2.1
  have ha := ambient_greatest d I z hf.2.1 hv hs ht
  have hη : ambientOrder S.sig A.sig U.sig = A.sig.kind.nu A.sig.dim - U.sig.dim := by
    rw [ambientOrder,reverseOrder,loss,hδ,he,max_eq_left (by norm_num)]
    unfold first unitOrder at hd
    linarith
  rw [hη] at ha
  refine ⟨p,q,c,I,hc,hp,hq,ha,fun h ↦ hf.2.2 ?_⟩
  have h' := pair_forces_integrable d I z hf.2.1 hv 1 1
    (by rw [unit_value]; exact measurable_const) h
  simpa only [unit_value] using h'

include d in
theorem balanced_split {κ : ℕ} (e : Split S.sig A.sig U.sig κ) :
    R.sig.p = R.sig.q := by
  rw [d.signature.left,d.signature.right,e.left,e.right]
  omega

theorem split_pair_failure_iff {κ : ℕ} (e : Split S.sig A.sig U.sig κ)
    (z : d.Phases) (hs : 0 < S.sig.rank) (ht : 0 < A.sig.rank)
    (hd : 0 < first S.sig A.sig (unitOrder A.sig)) :
    (¬ ConvergentPair A.native.geometry R.native.geometry S.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile (unitRep A) (LinearMap.mul ℂ ℂ)
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form)) ↔
      S.sig.kind = .Cstar ∧ S.sig.dim = 2*κ+4 := by
  have he : 0 < second S.sig A.sig U.sig := by rw [e.ambient_gap]; split <;> norm_num
  have h := lemma_7_11_pair_iff d I z he (Or.inl (balanced_split d e)) hs ht e
    (unit_bounded A) 1 1 (by rw [unit_value]; exact measurable_const)
    (by rw [unit_value]; exact (trivial A).2)
  have hf := printed_split_iff d.D d.src d.D' d.tgt e
  rw [PrintedFailure,split_iff d.D d.src d.D' d.tgt hs ht e (trivial A).1 (trivial A).2
    measurable_const,and_iff_right hd,and_iff_right he,and_iff_right hs,and_iff_right ht] at hf
  rw [h]
  exact hf

end BMSZ.Analysis.Sharp
