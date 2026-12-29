import CombUnipotent.Theory.JAMSJetProduct
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Finite coordinate derivatives of matrix curves -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem jet_of_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {p
    : ℂ → V} {u : V} (hp : HasDerivAt p u 0) :
    FiniteJet p u := by
  classical
  let b := Module.finBasis ℂ V
  have hcoord : ∀ i, FiniteJet (fun t ↦ b.repr (p t) i • b i)
      (b.repr u i • b i) := by
    intro i
    have hi : HasDerivAt (fun t ↦ b.repr (p t) i) (b.repr u i) 0 := by
      exact (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hp
    exact jet_const_deriv (b i) (fun t ↦ b.repr (p t) i) (b.repr u i) hi
  have hsum := jet_sum Finset.univ
    (fun i t ↦ b.repr (p t) i • b i)
    (fun i ↦ b.repr u i • b i) (fun i _ ↦ hcoord i)
  simpa only [b.sum_repr] using hsum

end BMSZ.Theory.Paper.JAMS.Family
