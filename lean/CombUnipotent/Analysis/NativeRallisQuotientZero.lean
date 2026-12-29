import CombUnipotent.Analysis.NativeRallisQuotientRows

/-! # Vanishing of every stabilizer fibre over an empty top cycle -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.RallisRange
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests BMSZ.Theory.GoodIntegral
open scoped Classical Fibres
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {S : ClassicalGroup} {ys : DualPart} {u : S.CoverData}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle}

set_option maxHeartbeats 700000 in
/-- Effectivity makes forgetting all markings conservative at zero,
even before reduction to the determinant characters. -/
theorem zero_orbit (h : (assignment u ys).has t v)
    (hz : MYD.forget v = 0) : onOrbit u ys t 0 := by
  obtain ⟨_,ht,F,f,hf,e⟩ := h
  let O := orbitRanks S.space ys
  let J := FamilyBounds.index S ys
  let W := (associated J (shared_covers u)).value f.compact
  have ha : fullClass u ys t W := ⟨ht,F,f,hf,rfl⟩
  have hn : (Stabilizer.full (shared S) O).Below 0 W := Layers.Computes.positive ha
  have hw : Stabilizer.weak (shared S) O W = 0 := by
    dsimp only [W]
    rw [weak_marked J (shared_covers u) (shared_normal S) hf]
    exact (congrArg MYD.forget e).trans hz
  have he : 0 = W := hn.eq_of_weak (by
    rw [map_zero]
    ext i
    rw [← weak_self,hw]
    rfl)
  refine ⟨MultiplicityFree.zero,F,f,hf,?_⟩
  change (W,0) ∈ paired _ _ _ _
  rw [← he]
  exact (paired _ _ _ _).zero_mem

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
