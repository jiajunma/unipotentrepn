import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionNoetherian
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionRow

/-! # Open multiplicities and the support of the graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
  [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {xs : DualPart} (O : OrbitRanks V xs)

/-- The open multiplicity without choosing a common annihilating power. -/
def multiplicity (E : Type) [AddCommGroup E] [Module (Poly V) E]
    [Module ℂ E] [IsScalarTower ℂ (Poly V) E] (j : SYD.Point) : ℤ :=
  ∑ᶠ k : ℕ, (finrank ℂ (Fibre (Layer E O.ideal k) (O.matrix j)) : ℤ)

theorem truncate {n : ℕ} (hn : power M O.ideal n = ⊥) {j} (hj : j ∈ O.points) :
    multiplicity O M j =
      ∑ k ∈ Finset.range n, (finrank ℂ (Fibre (Layer M O.ideal k) (O.matrix j)) : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra h
  have hnk : n ≤ k := le_of_not_gt (fun e ↦ h (Finset.mem_range.mpr e))
  have hp : power M O.ideal k = ⊥ := le_bot_iff.mp
    (le_trans (antitone_nat_of_succ_le (power_le M O.ideal) hnk) hn.le)
  apply hk
  change (finrank ℂ (Fibre (Layer M O.ideal k) (O.matrix j)) : ℤ) = 0
  rw [fibre_rank M (O.vanish j hj),hp]
  rw [Module.finrank_zero_of_subsingleton,Int.natCast_zero]

variable [IsNoetherian (Poly V) M]

theorem reads_of_support {v : SYD.Cycle}
    (h : v.support ⊆ O.points)
    (hs : Module.support (Poly V) M ⊆ PrimeSpectrum.zeroLocus (O.ideal : Set (Poly V)))
    (hm : ∀ j ∈ O.points, v j = multiplicity O M j) : O.reads M v := by
  obtain ⟨n,hn⟩ := nilpotent_of_support hs
  refine ⟨n,hn,fun k _ ↦ ?_,?_⟩
  · have : Module.Finite (Poly V) (power M O.ideal k) :=
      Module.Finite.of_fg (IsNoetherian.noetherian _)
    infer_instance
  · have he := Finsupp.sum_of_support_subset v h Finsupp.single
      (fun j _ ↦ Finsupp.single_zero j)
    rw [Finsupp.sum_single] at he
    exact he.trans (Finset.sum_congr rfl fun j hj ↦
      congrArg (Finsupp.single j) ((hm j hj).trans (truncate O hn hj)))

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
