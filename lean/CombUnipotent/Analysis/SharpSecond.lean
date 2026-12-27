import CombUnipotent.Analysis.SharpTrivial

/-! # Endpoint obstruction to the second conclusion on the actual quotient -/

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

variable (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual)
open ActualMargins

open QuotientDual Symplectic.Two
attribute [local instance] CompletedTensor.polynormable Two.model_poly

theorem unit_endpoint {S A U : Signature} (h : A.kind = S.kind.dual)
    (he : Exceptional S A U) :
    Symplectic.corrected S A (unitOrder A) = S.kind.nu S.dim - U.dim := by
  obtain ⟨hk,he,hd⟩ := (exceptional h).mp he
  have hδ : S.kind.delta = 4 := by
    rcases hk with hk|hk <;> norm_num [Kind.delta,Kind.mult,hk]
  rw [Symplectic.corrected,loss,hδ,hd,max_eq_left (by norm_num)]
  unfold second at he
  linarith

variable (d : Fock.OscillatorInput P) (cS : S.CoverData) (cA : A.CoverData)
  (hv : S.sig.p = S.sig.q ∨ ¬ unitaryGrade A.sig.kind)

include P h Q hU d cS cA hv

theorem second_failure (hf : PrintedFailure B C) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients (unitRep A) (LinearMap.mul ℂ ℂ))
        (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ Projects B I (unitRep A) ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      IsGreatest {η | Bounded S.native.geometry S.sig.kind.mult η S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)}
        (S.sig.kind.nu S.sig.dim - U.sig.dim) ∧
      ¬ Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim) U.sig.dim
        S.native.profile ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨hs,ht,he⟩ := (printed_failure_iff P h Q hU).mp hf
  obtain ⟨p,q,c,I,hc,hp,hq,_⟩ :=
    ClassicalGroup.proposition_6_12 P h (unit_continuous A) (unit_bounded A) hf.1
  have ha := unit_greatest P h I d cS cA hv hf.1 hs ht
  rw [unit_endpoint h he] at ha
  exact ⟨p,q,c,I,hc,hp,hq,ha,fun ⟨_,hlt,hb⟩ ↦ (ha.2 hb).not_gt hlt⟩

end BMSZ.Analysis.Sharp
