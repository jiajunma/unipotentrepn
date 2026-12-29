import CombUnipotent.Annihilator.WallStabilizerFree
import CombUnipotent.Annihilator.WallSigns
import CombUnipotent.Annihilator.VanishingRoots

/-! # Uniqueness of the surviving label at a dominant parameter
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem wall_unique (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)
    (hd : R.DominantWeight (lam + q.val)) (u v : R.weyl)
    (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _))
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (he : u.val (lam + q.val) = v.val (lam + q.val)) : u = v := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  let z := lam + q.val
  let g := v⁻¹ * u
  have hvg : v * g = u := mul_inv_cancel_left v u
  have hg : g.val z = z := by
    apply v.val.injective
    change (v*g).val z = v.val z
    rw [hvg]
    exact he
  obtain ⟨x, hx, hr, hx'⟩ := R.root_geometry.dominant 0
  rw [zero_add] at hr hx'
  have hp := R.pairing_dom (R.lattice_integer hx) hr hx'
  suffices h : g = 1 by rw [h, mul_one] at hvg; exact hvg.symm
  apply R.fixed_by_signs z g hg x hp
  intro a ha
  obtain ⟨b, hb, e⟩ := R.vanishing_image g z a ha
  rw [hg] at hb
  refine ⟨b, hb, ?_⟩
  rcases e with e | e
  · exact e
  have h₁ := R.negative_on_wall Q lam q hd x hp u hu a ha
  have h₂ := R.negative_on_wall Q lam q hd x hp v hv b hb
  rw [← hvg] at h₁
  change R.pairing (v.val (g.val a.val)) x < 0 at h₁
  rw [e, map_neg, R.pairing_neg_left] at h₁
  linarith

end BMSZ.Counting.Continuation.AV.Flag.Roots
