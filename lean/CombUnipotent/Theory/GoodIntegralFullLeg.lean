import CombUnipotent.Analysis.IntegralCycleFamilyEstimates

/-! # Retaining the marked class of the entire first lift -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot

variable {S A : ClassicalGroup} {xs : DualPart} (a : S.CoverData)
  (hd : A.sig.kind = S.sig.kind.dual)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  {w : MarkedCycle}

include hd in
theorem orbit (h : Bound a xs Ω r w) :
    ∃ v, onOrbit a xs (Symplectic.full Ω r) v ∧ v ≤ w := by
  obtain ⟨v,hv,hle⟩ := submark a.finite (tgtIndex S A xs)
    (tgt_covers a.standard.line A) (law hd).right.1 (law hd).right.2 h
  exact ⟨v,Marked.change (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite
    (law hd).right.1 (law hd).right.2 (index S xs) (shared_covers a) rfl
    (shared_normal S) (shared_correction S) hv,hle⟩

end BMSZ.Theory.GoodIntegral.FullBound
