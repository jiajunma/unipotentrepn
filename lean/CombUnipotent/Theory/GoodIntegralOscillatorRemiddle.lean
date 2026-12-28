import CombUnipotent.Theory.GoodIntegralOscillatorPhases
import CombUnipotent.Theory.GoodIntegralOscillatorBlocks

/-! # Replacing the middle real form while keeping the two specified block maps -/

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

namespace LowerFamily

variable {A U : ClassicalGroup}

structure Entry {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n) (H : ClassicalGroup) where
  l : ℕ
  m : ℕ
  n : ℕ
  row : ClassicalGroup.Diagram H A U R l m n
  phases : row.Phases
  left : row.j = d.j
  right : row.ι = d.ι
  space : row.space = d.space

variable {l m : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  (ph : d.Phases) (H : ClassicalGroup) (p : H.CoverData)
  (he : H.sig.kind = S.sig.kind)

include ph p he in
theorem replace : Nonempty (Entry d H) := by
  have ha : A.sig.kind = H.sig.kind.dual := by rw [he,d.src]
  have hu : U.sig.kind = H.sig.kind.dual := by rw [he,d.tgt]
  have ht := Fock.Matching.symm (S := H.sig) (T := U.sig) (Or.inl hu)
  have hr := Fock.matching_ambient d.signature ha hu
  obtain ⟨l,P,⟨D⟩,e⟩ := p.oscillator ph.source (Or.inl ha)
  obtain ⟨m,C,⟨D'⟩,e'⟩ := ph.target.oscillator p ht
  obtain ⟨n,O,⟨D₀⟩,e₀⟩ := ph.large.oscillator p hr
  let b : ClassicalGroup.Diagram H A U R l m n :=
    ⟨P,C,O,D,D',D₀,ha,hu,d.mp,d.space,d.j,d.ι,d.diagonal,d.genuine⟩
  exact ⟨⟨l,m,n,b,(normalized_iff p ph.source ph.target ph.large).mpr
    ⟨e,e',e₀⟩,rfl,rfl,rfl⟩⟩

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
