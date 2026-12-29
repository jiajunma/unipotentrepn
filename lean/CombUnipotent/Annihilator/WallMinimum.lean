import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.Multiplicities

/-! # A representative with no descents on the wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

variable (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)

/-- Membership in the wall group for a simple reflection is tested on
the coroot of the shifted parameter. -/
theorem on_wall (a : R.positive) (s : R.integralGroup lam)
    (hs : s.val = R.reflection a) :
    s ∈ Q.wall lam q ↔ (lam + q.val) (R.coroot a.val) = 0 := by
  change s.val.val (lam + q.val) = lam + q.val ↔ _
  rw [hs]
  change R.reflect a (lam + q.val) = _ ↔ _
  rw [R.reflect_apply, sub_eq_self, smul_eq_zero, or_iff_left ((R.complete _).mp a.prop).1]

/-- On a fibre of the full Weyl action, a minimum of the pairing with a
regular direction sends every positive vanishing root to a negative root.
Dominance of the parameter is unnecessary for existence. -/
theorem wall_minimum (w : R.weyl) :
    ∃ v : R.weyl, Disjoint (R.descents lam v) (Q.wall lam q : Set _) ∧
      v.val (lam + q.val) = w.val (lam + q.val) := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  let z := lam + q.val
  let S := Finset.univ.filter fun u : R.weyl ↦ u.val z = w.val z
  obtain ⟨x, hx, hr, hd⟩ := R.root_geometry.dominant 0
  rw [zero_add] at hr hd
  have hi := R.lattice_integer hx
  have hp := R.pairing_dom hi hr hd
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (fun u ↦ R.pairing (u.val x) x)
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have eq := (Finset.mem_filter.mp hv).2
  refine ⟨v, Set.disjoint_left.mpr ?_, eq⟩
  rintro s ⟨a, _, hs, ha⟩ hw
  have h0 : z (R.coroot a.val) = 0 := (R.on_wall Q lam q a s hs).mp hw
  have hm := hmin (v * R.reflection a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change v.val (R.reflect a z) = w.val z
    rw [R.reflect_apply, h0, zero_smul, sub_zero, eq]⟩)
  change R.pairing (v.val x) x ≤ R.pairing (v.val (R.reflect a x)) x at hm
  obtain ⟨n, hn⟩ := hi _ a.prop
  rw [R.reflect_apply, hn, map_sub, map_smul, R.pairing_sub] at hm
  have hpos : 0 < (n : ℝ) := pos_of_mul_pos_left
    (show 0 < (n : ℝ) * R.pairing a.val a.val by
      rw [← R.pairing_reflect x a n hn, R.pairing_comm]
      exact mul_pos (by norm_num) (hp a)) (R.pairing_pos a).le
  exact (sub_lt_self _ (mul_pos hpos (hp ⟨v.val a.val, ha⟩))).not_ge hm

theorem negative_on_simples (v : R.weyl)
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (a : R.positive) (hs : R.simpleIntegral lam a)
    (hz : (lam + q.val) (R.coroot a.val) = 0) : -v.val a.val ∈ R.positive := by
  rcases R.root_images v a with hp | hp
  · let s : R.integralGroup lam :=
      ⟨R.reflection a, Subgroup.subset_closure ⟨a, hs.1, rfl⟩⟩
    exact (Set.disjoint_left.mp hv (show s ∈ R.descents lam v from ⟨a, hs, rfl, hp⟩)
      ((R.on_wall Q lam q a s rfl).mpr hz)).elim
  exact hp

end BMSZ.Counting.Continuation.AV.Flag.Roots
