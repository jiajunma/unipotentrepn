import CombUnipotent.Annihilator.OrbitDrop
import CombUnipotent.Annihilator.OrbitHeight
import CombUnipotent.Annihilator.OrbitExtremal

/-! # Orbit sums from a multiplicity-one leading weight

The orbit that maximizes the pairing of a lower weight may differ
from its given position. Transport that weight inside the same
character by Weyl invariance before applying the strict inequality.
-/

namespace BMSZ.Counting.Continuation.AV.Tensors

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

theorem orbitCharacters_of_leading (T : Tensors Q) [Fintype R.weyl]
    (q : Q.Q) (hr : R.RegularWeight q.val) (hd : R.DominantWeight q.val)
    (h : ∀ δ : Q.Q, ∃ (u : R.weyl) (f : T.F),
      (T.weights f).count (Q.linear u δ) = 1 ∧
      ∀ β ∈ T.weights f, β ≠ Q.linear u δ →
        ∃ l : List R.positive, l ≠ [] ∧ β.val + (l.map Subtype.val).sum = u.val δ.val) :
    OrbitCharacters T := by
  obtain ⟨height, hmax⟩ := Q.orbit_height q
  apply orbitCharacters_of_extremal T height
  intro δ
  obtain ⟨u, f, hu, hl⟩ := h δ
  have hinj : Function.Injective (Q.linear u) := by
    intro a b he
    exact Subtype.ext (u.val.injective (congrArg Subtype.val he))
  have hc := Multiset.count_map_eq_count' (Q.linear u) (T.weights f) hinj δ
  rw [T.invariantCharacters u f, hu] at hc
  refine ⟨f, hc.symm, ?_⟩
  intro β hβ hout
  obtain ⟨w, hw⟩ := (hmax β).1
  have hm : Q.linear w β ∈ T.weights f := by
    rw [← T.invariantCharacters w f]
    exact Multiset.mem_map.mpr ⟨β, hβ, rfl⟩
  have hne : Q.linear w β ≠ Q.linear u δ := by
    intro he
    apply hout
    refine ⟨w⁻¹ * u, Subtype.ext ?_⟩
    change w.val.symm (u.val δ.val) = β.val
    exact w.val.symm_apply_eq.mpr (congrArg Subtype.val he.symm)
  obtain ⟨l, hnil, he⟩ := hl _ hm hne
  have dec := R.pairing_drop (Q.integral q.prop) hr hd (Q.linear w β).val l hnil
  rw [he] at dec
  have lt : (height β : ℝ) < (height δ : ℝ) := by
    rw [← hw]
    exact dec.trans_le ((hmax δ).2 u)
  exact_mod_cast lt

end BMSZ.Counting.Continuation.AV.Tensors
