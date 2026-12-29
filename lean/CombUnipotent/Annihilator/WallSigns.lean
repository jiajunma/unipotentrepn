import CombUnipotent.Annihilator.WallMinimum
import CombUnipotent.Annihilator.WallPairing

/-! # Propagation of the sign test over the vanishing subsystem
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

variable [Fintype R.weyl] (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)

/- The two integral summands of a vanishing root vanish at a dominant shift. -/
omit [Fintype R.weyl] in
theorem vanishing_add (hd : R.DominantWeight (lam + q.val))
    (a b c : R.positive) (hb : R.integral lam b.val) (hc : R.integral lam c.val)
    (he : a.val = b.val + c.val) (ha : (lam + q.val) (R.coroot a.val) = 0) :
    (lam + q.val) (R.coroot b.val) = 0 ∧ (lam + q.val) (R.coroot c.val) = 0 := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  have ha' := (R.wall_pairing_test _ hd a ⟨0, by simpa using ha⟩).2.mpr ha
  have hb' := R.wall_pairing_test _ hd b ((integral_shift Q lam q b.prop).mpr hb)
  have hc' := R.wall_pairing_test _ hd c ((integral_shift Q lam q c.prop).mpr hc)
  rw [he, R.pairing_add] at ha'
  exact ⟨hb'.2.mp (by linarith [hb'.1, hc'.1]), hc'.2.mp (by linarith [hb'.1, hc'.1])⟩

theorem negative_on_wall (hd : R.DominantWeight (lam + q.val))
    (x : B.Weight) (hx : ∀ a : R.positive, 0 < R.pairing a.val x)
    (v : R.weyl) (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (a : R.positive) (ha : (lam + q.val) (R.coroot a.val) = 0) :
    R.pairing (v.val a.val) x < 0 := by
  by_contra h
  let S := Finset.univ.filter fun b : R.positive ↦
    (lam + q.val) (R.coroot b.val) = 0 ∧ ¬ R.pairing (v.val b.val) x < 0
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image S (fun c ↦ R.pairing c.val x)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h⟩⟩
  obtain ⟨hz, hn⟩ := (Finset.mem_filter.mp hb).2
  apply hn
  by_cases s : R.simpleIntegral lam b
  · have hp := hx ⟨_, R.negative_on_simples Q lam q v hv b s hz⟩
    change 0 < R.pairing (-(v.val b.val)) x at hp
    rwa [R.pairing_neg_left, neg_pos] at hp
  have hi := (integral_shift Q lam q b.prop).mp ⟨0, by simpa using hz⟩
  obtain ⟨c, d, hc, hd', e⟩ := of_not_not fun h' ↦ s ⟨hi, h'⟩
  obtain ⟨h₁, h₂⟩ := R.vanishing_add Q lam q hd b c d hc hd' e hz
  have step (r : R.positive) (hr : (lam + q.val) (R.coroot r.val) = 0)
      (hlt : R.pairing r.val x < R.pairing b.val x) : R.pairing (v.val r.val) x < 0 := by
    by_contra h'
    exact hlt.not_ge (hm r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, h'⟩))
  rw [e, map_add, R.pairing_add]
  exact add_neg (step c h₁ (by rw [e, R.pairing_add]; exact lt_add_of_pos_right _ (hx d)))
    (step d h₂ (by rw [e, R.pairing_add]; exact lt_add_of_pos_left _ (hx c)))

end BMSZ.Counting.Continuation.AV.Flag.Roots
