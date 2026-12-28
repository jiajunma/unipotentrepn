import CombUnipotent.Theory.GoodIntegralOscillatorInput
import CombUnipotent.Analysis.SymplecticSummand

/-! # The ordinary and quaternionic rows give exactly the allowed doubled signatures -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open RootDensity ActualMargins

variable {A U : ClassicalGroup} {l m k κ : ℕ}
  (d : Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)

include d ha

theorem kind :
    R.sig.kind = if S.sig.kind = .M then .D else S.sig.kind.dual := by
  have he := (ha.ambient d.signature).2
  have hv := R.sig.valid
  have hn : R.sig.kind ≠ .B := by
    intro h
    rw [h,Valid,he] at hv
    omega
  rcases d.signature.kinds with ⟨ho,ht,_⟩ | ⟨h,_⟩
  · unfold ActualExtension.orth at ht ho
    rw [d.src] at ht
    rw [ho.resolve_left hn]
    cases hk : S.sig.kind <;> simp [hk,Kind.dual] at ht ⊢
  rw [h,d.src]
  cases hk : S.sig.kind <;> simp [Kind.dual]
  exact (hn (h.trans (d.src.trans (by rw [hk]; rfl)))).elim

theorem scope (hs : 2 ≤ S.sig.dim) : Appearing S.sig R.sig := by
  refine ⟨hs,kind d ha,(ha.ambient d.signature).2.symm,?_⟩
  have e := d.signature.left
  rcases ha with ⟨h,_⟩ | ⟨s,h,ht,hu,hd,_⟩
  · left
    rw [e,h.left,← h.ambient,Signature.dim]
    omega
  right
  refine ⟨hu,?_⟩
  have h' := h.ambient
  simp only [half,ht] at h'
  rw [Signature.dim] at h'
  rw [e,h.left,hd]
  omega

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
