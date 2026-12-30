import CombUnipotent.LeviExtension.FibreTranslatesFixed
import CombUnipotent.LeviExtension.PiecesTruncate
import CombUnipotent.LeviExtension.PiecesProjectedSum
import CombUnipotent.LeviExtension.FibreCancelParameter
import CombUnipotent.LeviExtension.FibreDivision

/-! # Division of the compact differential in the graded family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)

  {F : ℕ → End ℂ Y}

/-- All vectors in one compact span admit the same upper cutoff. -/
theorem translates_truncate
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hproj : ∀ m n y, F m (F n y) = if m = n then F n y else 0)
    {n : ℕ} {y w : Y} (hy : ∑ i ∈ Finset.range n, F i y = y)
    (hw : w ∈ translates E.ρ y) {i : ℕ} (hi : n ≤ i) :
    F i w = 0 := by
  let p := ∑ j ∈ Finset.range n, F j
  have hc (k : G) (x : Y) : p (E.ρ k x) = E.ρ k (p x) :=
    pieces_projected_sum F (fun k ↦ (E.ρ k).restrictScalars ℂ) hk n k x
  have hp : p y = y := by unfold p; rw [LinearMap.sum_apply]; exact hy
  have hv := fibre_translates_fixed E.ρ p hc hw hp
  change (∑ j ∈ Finset.range n, F j) w = w at hv
  rw [LinearMap.sum_apply] at hv
  exact pieces_truncate F hproj hv hi

/-- A simultaneous compact translate realizing the differential on
finitely many pieces extends to the entire vector. -/
theorem compact_translate_divides
    (h : ∀ x y : Y, (∀ n, E.e (F n x) = E.e (F n y)) → x = y)
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hproj : ∀ m n y, F m (F n y) = if m = n then F n y else 0)
    (ht : Raises F (fun y ↦ t • y)) (hd : ∀ a, Raises F (E.D a))
    {n : ℕ} {y w : Y} (hy : ∑ i ∈ Finset.range n, F i y = y)
    (hw : w ∈ translates E.ρ y) (a : Q.g)
    (he : ∀ i : Fin n, E.e (F i w) = M.D a (E.e (F i y))) :
    E.D a y = t • w := by
  apply h
  intro i
  cases i with
  | zero => rw [(hd a).1,ht.1]
  | succ i =>
    rw [(hd a).2,ht.2,E.filtration_parameter,E.lie]
    by_cases hi : i < n
    · exact (he ⟨i,hi⟩).symm
    · have hn := le_of_not_gt hi
      rw [pieces_truncate F hproj hy hn,E.translates_truncate hk hproj hy hw hn,
        map_zero,map_zero]

/-- The polynomial quotient is forced to be plane-linear by cancellation. -/
theorem linear_compact_quotient
    (ht : Function.Injective (fun y : Y ↦ t • y)) (a : Q.g)
    (hs : ∀ y, ∃ w ∈ translates E.ρ y, E.D a y = t • w) :
    ∃ d : End Plane Y, (∀ y, d y ∈ translates E.ρ y) ∧ ∀ y, E.D a y = t • d y := by
  choose u hu hv using hs
  obtain ⟨d,hd⟩ := fibre_division (E.D a) ht u hv
  exact ⟨d,fun y ↦ by rw [hd]; exact hu y,fun y ↦ by rw [hd,hv]⟩

end BMSZ.Theory.LeviExtension.LocalEvaluation
