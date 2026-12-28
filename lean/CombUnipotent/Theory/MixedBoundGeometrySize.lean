import CombUnipotent.Theory.MixedBoundColumnsRigidity
import CombUnipotent.Theory.MixedBoundActionSmooth
import CombUnipotent.Theory.MixedParameterUniform

/-! # Size and parity of the full Barbasch–Vogan dual on a stage -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


theorem target_size (ho : DualOrbit S.rows (root S.sig.kind)) :
    u.orbit.sum = finrank ℂ S.V := by
  rw [OrbitFrame.orbit,YoungDiagram.sum_colLens_eq_card,ho.bv_card,S.dimension_eq]
  have h := S.dimension
  generalize S.sig.kind = s at h ⊢
  cases s <;> simp only [orbitDim,root,Kind.shift,add_zero] at h ⊢ <;> try exact_mod_cast h.symm
  all_goals
    have he : S.sig.dim + 1 = S.rows.sum := by
      exact_mod_cast (show (S.sig.dim : ℝ) + 1 = S.rows.sum by linarith)
    omega

theorem target_even : EvenRanks (orthogonal S.sig.kind) (Orbit.ranks u.orbit) := by
  let o := orthogonal (ordinary (root S.sig.kind))
  let ys := bvFull S.rows (root S.sig.kind)
  have hs : S.rows.SortedGE := List.sortedGE_iff_pairwise.mpr S.sorted
  have he : EvenRanks o (Orbit.ranks ys) :=
    (collapse_partition (bvRaw_sorted hs o (badParity (root S.sig.kind))) o).even
  have hk : orthogonal S.sig.kind = o := by unfold o; cases S.sig.kind <;> rfl
  rw [hk]
  intro i hi
  have h : u.orbit.sum = ys.sum := by
    rw [OrbitFrame.orbit,YoungDiagram.sum_colLens_eq_card,card_diagram]
  have eq : Orbit.ranks u.orbit i = Orbit.ranks ys i := by
    clear hi
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [ranks_step,ranks_step ys,u.orbit_column] at ih
      exact Nat.add_left_cancel ih
  rw [eq]
  exact he i hi

end BMSZ.Theory.MixedBound
