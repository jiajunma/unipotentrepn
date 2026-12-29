import CombUnipotent.LeviExtension.JointFibre
import CombUnipotent.LeviExtension.LayerConditions

/-! # Equality of the two cycle predicates for the same graded module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module MvPolynomial
open scoped Classical

variable (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (Poly U) M]
    [IsScalarTower ℂ (Poly U) M]

attribute [local instance] jointModule joint_tower
open Analysis.SectionTen Cycle.Stabilizer.FamilyBounds Orbit

variable {xs : DualPart} (O : OrbitRanks U xs)

/-- Read the weak cycle in the joint polynomial algebra. The nilpotence
and finite generation conditions are imposed on the joint module itself. -/
def jointReads (v : SYD.Cycle) : Prop :=
  let J := O.ideal.comap (project U V).toRingHom
  ∃ n, power M J n = ⊥ ∧
    (∀ k < n, Module.Finite (JointRing U V) (Layer M J k)) ∧
    v = ∑ j ∈ O.points, Finsupp.single j
      (∑ k ∈ Finset.range n, (finrank ℂ (jointFibre U V M O.ideal (O.matrix j) k) : ℤ))

theorem joint_reads_iff (v : SYD.Cycle) :
    jointReads U V M O v ↔ O.reads M v := by
  have h := joint_descent U V M
  have g := h.finite_layer (rename Sum.inl).toRingHom (section_project U V) O.ideal
  simp only [jointReads,OrbitRanks.reads,OrbitRanks.weak,h.power_zero,g,joint_rank]

end BMSZ.Theory.LeviExtension
