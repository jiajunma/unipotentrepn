import CombUnipotent.Theory.GoodIntegralOscillatorLadderActual

/-! # Haar strictness and irreducibility for a split doubled space -/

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


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

include h ph

theorem haar_unitary (D : SiegelSeed.Frame R.space)
    (ha : Admissible R.dk R.native.K.subtype (residual d.ambient)) :
    UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) := by
  obtain ⟨k,a⟩ := SiegelDistribution.aligned D d.D₀.howe d.D₀.basis
  exact strict a h ph ha

theorem haar_simple (D : SiegelSeed.Frame R.space) (hh : FiniteHowe d.ambient) :
    Positive.Irreducible (trivialFull d.ambient) := by
  obtain ⟨k,a⟩ := SiegelDistribution.aligned D d.D₀.howe d.D₀.basis
  exact irreducible a h ph hh

theorem exact_kernel (D : SiegelSeed.Frame R.space)
    (ha : Admissible R.dk R.native.K.subtype (residual d.ambient)) :
    (SiegelVacuum.average d h).ker = relations (Symplectic.source d.ambient) := by
  ext x
  rw [← zero_iff h ph D x,← Submodule.Quotient.mk_eq_zero]
  let q := proj (Symplectic.source d.ambient)
  change (Average.haar d h (q x) (q x)).re = 0 ↔ q x = 0
  constructor
  · intro hx
    by_contra hn
    exact ((haar_unitary h ph D ha).positive _ hn).ne' hx
  intro hx
  rw [hx,map_zero,Complex.zero_re]

theorem model_of_finite (he : Appearing S.sig R.sig)
    (hs : S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar)
    (D : SiegelSeed.Frame R.space) (hh : FiniteHowe d.ambient) :
    (Problem.mk S R ph.middle ph.large he).Model := by
  refine ⟨n,d.ambient,⟨d.D₀⟩,ph.ambient.normalized _ _ he.matching,?_⟩
  change Criterion d.ambient
  rw [Criterion,ite_eq_left hs]
  exact ⟨hh,_,spectrum (haar_unitary h ph D
    (InductionStep.admissible (complete _) (inverse_compact _) hh.multiplicity))⟩

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
