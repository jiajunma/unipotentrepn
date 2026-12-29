import CombUnipotent.LeviExtension.JointAction
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionSupport

/-! # Weak multiplicities on the zero section of the joint support -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module MvPolynomial
open scoped Classical

variable (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (Poly U) M]
    [IsScalarTower ℂ (Poly U) M]

attribute [local instance] jointModule joint_tower
open Analysis.SectionTen Cycle.Stabilizer.FamilyBounds Orbit

abbrev jointFibre (J : Ideal (Poly U)) (x : End ℂ U) (n : ℕ) :=
  let X := Layer M (J.comap (project U V).toRingHom) n
  X ⧸ multiple X (RingHom.ker (pairEval x (0 : End ℂ V)))

theorem joint_rank (J : Ideal (Poly U)) (x : End ℂ U) (n : ℕ) :
    finrank ℂ (jointFibre U V M J x n) = finrank ℂ (Fibre (Layer M J n) x) := by
  unfold jointFibre
  rw [zero_ideal]
  exact (joint_descent U V M).fibre_rank J (point x).asIdeal n

variable {xs : DualPart} (O : OrbitRanks U xs)

/-- Use the actual maximal ideal of the pair and all powers of the
inverse image of the orbit ideal in the joint algebra. -/
def jointMultiplicity (j : SYD.Point) : ℤ :=
  ∑ᶠ k : ℕ, (finrank ℂ (jointFibre U V M O.ideal (O.matrix j) k) : ℤ)

theorem joint_multiplicity (j : SYD.Point) :
    jointMultiplicity U V M O j = Weak.multiplicity O M j := by
  simp only [jointMultiplicity,joint_rank,Weak.multiplicity]

theorem joint_reads {v : SYD.Cycle} (h : O.reads M v) :
    v = ∑ j ∈ O.points, Finsupp.single j (jointMultiplicity U V M O j) := by
  obtain ⟨n,hn,_,rfl⟩ := h
  apply Finset.sum_congr rfl
  intro j hj
  rw [joint_multiplicity,Weak.truncate O hn hj]

end BMSZ.Theory.LeviExtension
