import CombUnipotent.Analysis.SharpExceptional

/-! # All signatures violating the printed Fubini step for a trivial source -/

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

/-- Both numerical hypotheses of Proposition 7.4 hold at the natural
order of the trivial representation, but (7.8) is not absolutely convergent. -/
def PrintedFailure (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m) : Prop :=
  0 < first S.sig A.sig (unitOrder A.sig) ∧ 0 < second S.sig A.sig U.sig ∧
    ¬ Integrable (integrand B (fun _ ↦ 1) (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg)

include P h Q hU

theorem printed_failure_iff : PrintedFailure B C ↔
    0 < S.sig.rank ∧ 0 < A.sig.rank ∧ Exceptional S.sig A.sig U.sig := by
  rw [PrintedFailure,exceptional h]
  have fail := fun hs ht ↦ failure_iff P h Q hU hs ht (trivial A).1 (trivial A).2 measurable_const
  constructor
  · rintro ⟨hd,he,hf⟩
    have hr : 0 < S.sig.rank ∧ 0 < A.sig.rank := by
      by_contra hn
      exact hf ((trivial_iff P h Q hU).mpr ⟨fun _ ↦ hd,fun _ ↦ he,fun hs ht ↦ (hn ⟨hs,ht⟩).elim⟩)
    obtain ⟨hx,hy,hz⟩ := (fail hr.1 hr.2 hd he).mp hf
    exact ⟨hr.1,hr.2,hx,hy,even_initial hx hd hz⟩
  · rintro ⟨hs,ht,hx,hy,hz⟩
    have hd := lt_of_lt_of_eq (by norm_num : (0:ℝ) < 2) hz.symm
    have he := lt_of_lt_of_eq (by norm_num : (0:ℝ) < 2) hy.symm
    exact ⟨hd,he,(fail hs ht hd he).mpr ⟨hx,hy,hz.le⟩⟩

theorem printed_split_iff {κ : ℕ} (e : Split S.sig A.sig U.sig κ) :
    PrintedFailure B C ↔
      0 < S.sig.rank ∧ 0 < A.sig.rank ∧ S.sig.kind = .Cstar ∧ S.sig.dim = 2*κ+4 := by
  rw [printed_failure_iff P h Q hU,exceptional_split e]

theorem failed_endpoint {κ : ℕ} (e : Split S.sig A.sig U.sig κ) (hf : PrintedFailure B C) :
    unitOrder A.sig = -(κ:ℝ) - 1 ∧
    -(κ:ℝ) - 3 < unitOrder A.sig ∧
    second S.sig A.sig U.sig = 2 ∧ first S.sig A.sig (unitOrder A.sig) = 2 := by
  obtain ⟨_,_,hx⟩ := (printed_failure_iff P h Q hU).mp hf
  have hs := ((exceptional_split e).mp hx).1
  obtain ⟨_,he,hd⟩ := (exceptional h).mp hx
  refine ⟨?_,?_,he,hd⟩ <;> rw [e.first_gap,hs] at hd <;> norm_num at hd <;> linarith

end BMSZ.Analysis.Sharp
