import CombUnipotent.Annihilator.OrbitInteger
import CombUnipotent.Annihilator.OrbitAverage

/-! # A natural height obtained from the Weyl orbit

The maximum is attained, nonnegative and integral. This avoids
any discreteness assumption on the central coordinates of the lattice.
-/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots.Lattice

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} (Q : R.Lattice) [Fintype R.weyl]

theorem orbit_height (q : Q.Q) :
    ∃ height : Q.Q → ℕ, ∀ x : Q.Q,
      (∃ w : R.weyl, R.pairing (w.val x.val) q.val = (height x : ℝ)) ∧
      ∀ u : R.weyl, R.pairing (u.val x.val) q.val ≤ (height x : ℝ) := by
  let p (x : Q.Q) (n : ℕ) : Prop :=
    (∃ w : R.weyl, R.pairing (w.val x.val) q.val = (n : ℝ)) ∧
    ∀ u : R.weyl, R.pairing (u.val x.val) q.val ≤ (n : ℝ)
  suffices h : ∀ x, ∃ n, p x n from
    ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec⟩
  intro x
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ
    (fun w : R.weyl ↦ R.pairing (w.val x.val) q.val) Finset.univ_nonempty
  obtain ⟨v, hv⟩ := R.exists_nonneg_pairing x.val q.val
  obtain ⟨n, hn⟩ := Q.pairing_nat (Q.linear w x) q
    (hv.trans (hw v (Finset.mem_univ _)))
  change R.pairing (w.val x.val) q.val = (n : ℝ) at hn
  exact ⟨n, ⟨w, hn⟩, fun u ↦ (hw u (Finset.mem_univ _)).trans_eq hn⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots.Lattice
