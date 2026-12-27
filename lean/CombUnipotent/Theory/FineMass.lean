import CombUnipotent.Theory.FineExact
import CombUnipotent.Theory.DistributionFiltration

/-! # Compute compact multiplicities on a whole finite-length smooth model -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory Module
open UnitaryLift (ShortExact)
namespace FineExterior
variable {G K J : Type} [Group G] [Group K] {i : K →* G}
  {T : Action K} {U X Y : Action G}
open Analysis.OpenCell.Frechet
variable [Fintype J] {A : CharacterSpace G} {I : Type} {σ : I → Action G}
  {w : I →₀ ℕ} {R : J → Action K}

theorem zero_mass (i : K →* G) (R : J → Action K) (hz : Subsingleton X.V) :
    mass i R X = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have : Subsingleton (Hom i (R j) X) := by
    constructor
    intro a b
    ext v
    exact Subsingleton.elim _ _
  exact finrank_zero_of_subsingleton

variable [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsMulLeftInvariant]

variable (e : ShortExact U X Y)
  (types : ∀ j, FiniteDimensional ℂ (R j).V)
  (strong : ∀ j v, Continuous fun k ↦ (R j).act k v)

include dk types strong

include e in
theorem additive (hx : Regular i X) (hy : Regular i Y)
    (finite : ∀ j, FiniteDimensional ℂ (Hom i (R j) X)) :
    mass i R X = mass i R U + mass i R Y := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let := finite j
  let := types j
  exact rank_add dk e hx hy.poly (strong j)

theorem decomposition (reg : ∀ Z ∈ A.cw, Regular i Z) (fil : A.Filtration σ X w)
    (finite : ∀ j, FiniteDimensional ℂ (Hom i (R j) X)) :
    mass i R X = w.sum (fun t m ↦ m * mass i R (σ t)) := by
  induction fil with
  | zero mem null =>
    rw [zero_mass i R null,Finsupp.sum_zero_index]
  | @step U V m t prev mem fac seq ih =>
    have hu (j : J) : FiniteDimensional ℂ (Hom i (R j) U) := by
      let := finite j
      exact FiniteDimensional.of_injective _ (injective seq i (R j))
    rw [additive dk seq types strong (reg _ mem) (reg _ fac) finite,ih hu,
      Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (by simp),one_mul]

end FineExterior

end BMSZ.Theory
