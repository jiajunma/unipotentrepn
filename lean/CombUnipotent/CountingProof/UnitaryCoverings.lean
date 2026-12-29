import CombUnipotent.CountingProof.UnitaryRange
import CombUnipotent.CountingProof.UnitaryTopology

/-! # The topological covering of the unitary block subgroup

Restrict the target to the full preimage of the block subgroup.
The covered map has two sheets, at every signature. For odd ordinary
rank there are two sheets before forgetting the extra bad sign.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
open Topology
variable {cv : Bool} {p q : Signs}

theorem closed_range (h : cv = true → b.1 = true ∧ g.1 = true) :
    IsClosed ((merge cv h).range : Set (group (ambient cv b g))) := by
  change IsClosed {y | y ∈ (merge cv h).range}
  simp only [merge_range]
  refine isClosed_eq (projection_cont _) (diagonal_cont ?_ ?_)
  · exact (projection_cont _).matrix_submatrix _ _
  · exact (projection_cont _).matrix_submatrix _ _

theorem merge_ker_finite (h : cv = true → b.1 = true ∧ g.1 = true) :
    ((merge cv h).rangeRestrict.ker : Set (group b × group g)).Finite := by
  have hf (a : GroupLabel) : {x : group a | projection a x = 1}.Finite := by
    rcases a with ⟨c, r⟩
    cases c
    · apply (Set.finite_singleton (1 : group (false, r))).subset
      intro x hx
      exact plain_injective rfl ((show projection _ x = 1 from hx).trans (map_one _).symm)
    · apply (Set.Finite.insert (1 : group (true, r)) (Set.finite_singleton (signFlip r))).subset
      intro x hx
      exact (sign_kernel x).mp hx
  apply ((hf b).prod (hf g)).subset
  intro x hx
  have e : (merge cv h).rangeRestrict x = 1 := hx
  exact merge_base h (congrArg Subtype.val e)

theorem merge_covering (h : cv = true → b.1 = true ∧ g.1 = true) :
    IsCoveringMap (merge cv h).rangeRestrict := by
  let : LocallyCompactSpace (group b) := locally_compact b
  let : LocallyCompactSpace (group g) := locally_compact g
  let : SecondCountableTopology (group b) := second_countable b
  let : SecondCountableTopology (group g) := second_countable g
  let : LocallyCompactSpace (group (ambient cv b g)) := locally_compact _
  let : LocallyCompactSpace (merge cv h).range := (closed_range h).locallyCompactSpace
  exact covering_of_finite _ ((merge_cont h).subtype_mk _)
    (merge cv h).rangeRestrict_surjective (merge_ker_finite h)

theorem fiber_iff {G H : Type*} [Group G] [Group H] {f : G →* H} {d : G}
    (hk : ∀ x, f x = 1 ↔ x = 1 ∨ x = d) (x y : G) :
    f x = f y ↔ x = y ∨ x = d * y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hk, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

theorem covered_fiber (x y : group (true, p) × group (true, q)) :
    merge true (by simp) x = merge true (by simp) y ↔
      x = y ∨ x = (signFlip p, signFlip q) * y :=
  fiber_iff covered_kernel x y

theorem odd_fiber (x y : group (true, p) × group (false, q)) :
    merge false (by simp) x = merge false (by simp) y ↔
      x = y ∨ x = (signFlip p, 1) * y :=
  fiber_iff odd_kernel x y

end BMSZ.Counting.Standard.UnitaryBlocks
