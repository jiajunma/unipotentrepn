import CombUnipotent.Theory.SectionTwist

/-! # Actual geometric intertwiner for twisting parabolic induction by the determinant -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

variable [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action H} {Y : Action G} {S : Sections A X Y}
    {Z : Set (ℝ → G)}
    {X' : Action M} {Y' : Action G} {S' : Sections A X' Y'} {δ : G →* ℂ}

open GoodTower (twist)
open Analysis.OpenCell.Compact (Direction)

namespace Change
variable (c : Change S S' δ)

include c in
theorem equivalence (m : Full S Z) (n : Full S' Z) (hc : Continuous δ)
    (hδ : ∀ a, δ a * δ a = 1) (dirs : ∀ d ∈ Z, Direction d) :
    Nonempty (Action.Match (twist δ Y) Y') := by
  obtain ⟨T,hT⟩ := c.transfer m n hc hδ dirs
  obtain ⟨R,hR⟩ := (c.inverse hδ).transfer n m hc hδ dirs
  have hr : Function.LeftInverse R T := by
    intro y
    apply same S
    intro a
    rw [hR,hT,map_smul,← mul_smul,hδ,one_smul]
    exact c.e.symm_apply_apply _
  have ht : Function.RightInverse R T := by
    intro y
    apply same S'
    intro a
    rw [hT,hR,map_smul,← mul_smul,hδ,one_smul]
    exact c.e.apply_symm_apply _
  refine matched (V := twist δ Y) ⟨m.complete.count,m.complete.complete⟩
    n.complete T ?_ hr.injective ht.surjective
  intro g y
  change Y.V at y
  change T (δ g • Y.act g y) = Y'.act g (T y)
  apply same S'
  intro a
  rw [map_smul,map_smul,smul_apply,hT,S.translate,S'.translate,hT,map_mul δ,
    ← mul_smul,mul_comm (δ g)]

end Change
end SmoothInduction

end BMSZ.Theory
