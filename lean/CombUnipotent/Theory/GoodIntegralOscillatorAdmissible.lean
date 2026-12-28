import CombUnipotent.Theory.GoodIntegralOscillatorActual
import CombUnipotent.Analysis.QuotientDualDescent

/-! # Admissibility of the Rallis quotient in arbitrary oscillator coordinates -/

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
  (d : ClassicalGroup.Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)
  (ph : d.Phases)

theorem Criterion.admits (h : Criterion Ω) :
    Admissible R.dk R.native.K.subtype (residual Ω) := by
  apply InductionStep.admissible (complete Ω) (inverse_compact Ω)
  unfold Criterion at h
  split at h
  · exact h.1.multiplicity
  exact h.2.2.some.finite

include d ph in
theorem admissible_of_model (he : Appearing S.sig R.sig)
    (h : ∃ (j : ℕ) (Ψ : Oscillator (R.G × S.G) j),
      Nonempty (DualPair R.native.defining S.native.defining Ψ) ∧
      Normalized Ψ ph.large.standard.line ph.middle.standard.line ∧ Criterion Ψ) :
    Admissible R.dk R.native.K.subtype (residual d.ambient) := by
  obtain ⟨j,Ω,⟨D⟩,hp,hc⟩ := h
  let P : OscillatorChoice.Standard R S := ⟨j,Ω,D,ph.large,ph.middle,hp⟩
  let Q : OscillatorChoice.Standard R S :=
    ⟨n,d.ambient,d.D₀,ph.large,ph.middle,ph.ambient.normalized _ _ he.matching⟩
  obtain ⟨T,_,ht⟩ := P.equivalent Q he.matching
  exact Admissible.descend (ρ := residual d.ambient)
    (descend T ht) (surjective T ht) (intertwines T ht) hc.admits

include d ha ph in
theorem actual_admissible (h : ClassicalInput) (hs : 2 ≤ S.sig.dim) :
    Admissible R.dk R.native.K.subtype (residual d.ambient) :=
  admissible_of_model d ph (scope d ha hs) (h ph.middle ph.large (scope d ha hs))

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
