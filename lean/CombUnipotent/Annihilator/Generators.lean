import CombUnipotent.Annihilator.RootImages
import CombUnipotent.Annihilator.SimpleSystem
import CombUnipotent.Annihilator.RootInteger
import CombUnipotent.Annihilator.Dominance

/-!
# Generation by simple reflections on the whole Cartan dual
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

section Pairing
variable [Fintype R.weyl]

theorem pairing_add (x y q : B.Weight) :
    R.pairing (x+y) q = R.pairing x q + R.pairing y q := by
  simp only [pairing,map_add,LinearMap.add_apply,Complex.add_re,add_mul,Finset.sum_add_distrib]

theorem pairing_neg_left (x y : B.Weight) :
    R.pairing (-x) y = -R.pairing x y := by
  rw [R.pairing_comm,R.pairing_neg,R.pairing_comm]

/-- Any positive system tested by a strictly positive additive function
can be tested on its indecomposable elements. -/
theorem extend_positive (q : B.Weight) (hq : ∀ a : R.positive, 0 < R.pairing a.val q)
    (d : R.weyl) (hs : ∀ a : R.simples, 0 < R.pairing (d.val a.val.val) q) :
    ∀ a : R.positive, 0 < R.pairing (d.val a.val) q := by
  intro a
  by_contra h
  let S := Finset.univ.filter fun b : R.positive ↦ ¬ 0 < R.pairing (d.val b.val) q
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  obtain ⟨b,hb,hm⟩ := Finset.exists_min_image S
    (fun x ↦ R.pairing x.val q) ⟨a,ha⟩
  have hn := (Finset.mem_filter.mp hb).2
  apply hn
  by_cases s : R.simpleIntegral 0 b
  · exact hs ⟨b,s⟩
  have hi (x : R.positive) : R.integral 0 x.val := ⟨0,by simp⟩
  obtain ⟨x,y,_,_,e⟩ := of_not_not fun h' ↦ s ⟨hi b,h'⟩
  have step (z : R.positive) (hz : R.pairing z.val q < R.pairing b.val q) :
      0 < R.pairing (d.val z.val) q := by
    by_contra h'
    exact hz.not_ge (hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
  rw [e,map_add,R.pairing_add]
  exact add_pos (step x (by rw [e,R.pairing_add]; exact lt_add_of_pos_right _ (hq y)))
    (step y (by rw [e,R.pairing_add]; exact lt_add_of_pos_left _ (hq x)))

end Pairing

/-- A Weyl element preserving the positive system fixes its regular sum. -/
theorem fixes_positive (hg : RootGeometry R) (d : R.weyl)
    (h : ∀ a : R.positive, d.val a.val ∈ R.positive) : d = 1 := by
  have he : R.positive.image d.val = R.positive := by
    apply Finset.eq_of_subset_of_card_le
    · intro _ hx
      obtain ⟨x,hm,rfl⟩ := Finset.mem_image.mp hx
      exact h ⟨x,hm⟩
    rw [Finset.card_image_of_injective _ d.val.injective]
  apply hg.free _ hg.regular
  change d.val (∑ x ∈ R.positive, x) = ∑ x ∈ R.positive, x
  rw [map_sum]
  exact (Finset.sum_image (s := R.positive) (f := fun x ↦ x) d.val.injective.injOn).symm.trans
    (by rw [he])

/-- Maximize the invariant form on a right coset. The regular point is in
the root lattice by the dominant-direction input. -/
theorem generated (hg : RootGeometry R) : R.Generated := by
  have := hg.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let S := Subgroup.closure (Set.range fun a : R.simples ↦ R.reflection a.val)
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨q,hq,hr,hd⟩ := hg.dominant 0
  rw [zero_add] at hr hd
  have hiq := R.lattice_integer hq
  have hp := R.pairing_dom hiq hr hd
  apply top_unique
  intro w _
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun u : S ↦ R.pairing ((w*u.val).val q) q) Finset.univ_nonempty
  let d := w * u.val
  have ha (a : R.positive) : 0 < R.pairing (d.val a.val) q ∨ R.pairing (d.val a.val) q < 0 := by
    rcases R.root_images d a with h|h
    · exact Or.inl (hp ⟨_,h⟩)
    · have ht : 0 < R.pairing (-d.val a.val) q := hp ⟨_,h⟩
      rw [R.pairing_neg_left] at ht
      exact Or.inr (neg_pos.mp ht)
  have hs (b : R.simples) : 0 < R.pairing (d.val b.val.val) q := by
    let a := b.val
    let s : S := ⟨R.reflection a,Subgroup.subset_closure ⟨b,rfl⟩⟩
    have ht := hu (u*s) (Finset.mem_univ _)
    rw [show (u*s).val = u.val*s.val from rfl,← mul_assoc] at ht
    change R.pairing (d.val (R.reflect a q)) q ≤ R.pairing (d.val q) q at ht
    obtain ⟨n,he⟩ := hiq _ a.prop
    rw [R.reflect_apply,he,map_sub,map_smul,R.pairing_sub] at ht
    have hn : 0 < (n : ℝ) := pos_of_mul_pos_left
      (show 0 < (n : ℝ) * R.pairing a.val a.val by
        rw [← R.pairing_reflect q a n he,R.pairing_comm]
        exact mul_pos (by norm_num) (hp a)) (R.pairing_pos a).le
    exact (ha a).resolve_right (fun h ↦ by linarith [mul_neg_of_pos_of_neg hn h])
  have h1 : d = 1 := by
    apply R.fixes_positive hg
    intro a
    rcases R.root_images d a with h|h
    · exact h
    have ht : 0 < R.pairing (-d.val a.val) q := hp ⟨_,h⟩
    rw [R.pairing_neg_left] at ht
    exact ((R.extend_positive q hp d hs a).not_gt (neg_pos.mp ht)).elim
  have he : w = u.val⁻¹ := (eq_inv_iff_mul_eq_one).mpr h1
  rw [he]
  exact S.inv_mem u.prop

end BMSZ.Counting.Continuation.AV.Flag.Roots
