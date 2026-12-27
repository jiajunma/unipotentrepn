import CombUnipotent.Analysis.SharpFubini

/-! # Sharp tests in Proposition 7.4 and Lemma 7.11 -/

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
open ActualMargins

theorem both {S T : Signature} {D E : ℝ} (hs : 0 < S.rank) (ht : 0 < T.rank) :
    Margins S T S.kind.alpha S.kind.beta D E ↔ 0 < D ∧ 0 < E ∧ S.kind.delta < D + E := by
  constructor
  · intro hm
    have h := hm.diagonal hs ht
    rw [S.kind.beta_eq] at h
    exact ⟨hm.source ht,hm.middle hs,(mul_lt_mul_iff_right₀ S.kind.alpha_pos).mp h⟩
  · rintro ⟨hd,he,h⟩
    exact ⟨fun _ ↦ hd,fun _ ↦ he,fun _ _ ↦ (S.kind.beta_eq).trans_lt
      (mul_lt_mul_of_pos_left h S.kind.alpha_pos)⟩

variable (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual) (hs : 0 < S.sig.rank) (ht : 0 < A.sig.rank)

include P h Q hU hs ht

theorem failure_iff (hu : Upper A μ f) (hl : Attains A μ f) (hf : Measurable f)
    (hd : 0 < first S.sig A.sig μ) (he : 0 < second S.sig A.sig U.sig) :
    (¬ Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg)) ↔
      (S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar) ∧ second S.sig A.sig U.sig = 2 ∧
      first S.sig A.sig μ ≤ 2 := by
  rw [vacuum_iff P h Q hU hu hl hf,both hs ht, and_iff_right hd,and_iff_right he]
  exact ActualMargins.proposition_7_4 _ _ _ h hU hd he

theorem split_iff {κ : ℕ} (e : Split S.sig A.sig U.sig κ)
    (hu : Upper A μ f) (hl : Attains A μ f) (hf : Measurable f) :
    Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) ↔
    -(κ : ℝ) - 1 < μ := by
  rw [vacuum_iff P h Q hU hu hl hf,both hs ht]
  constructor
  · rintro ⟨hd,he,hj⟩
    apply (e.lemma_7_11_second hd).1.mp
    unfold exponent loss
    unfold second at he hj
    rw [lt_sub_iff_add_lt]
    rcases le_total (S.sig.kind.delta - first S.sig A.sig μ) 0 with hx | hx
    · rw [max_eq_right hx]
      linarith
    · rw [max_eq_left hx]
      linarith
  · intro he
    obtain ⟨hd,he,hj,_⟩ := e.theorem_7_12 he
    exact ⟨hd,he,hj⟩

end BMSZ.Analysis.Sharp
