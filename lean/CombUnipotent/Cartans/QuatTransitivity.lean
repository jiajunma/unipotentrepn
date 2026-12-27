import CombUnipotent.Cartans.QuatCharts

/-! # One orbit on each admissible quaternionic Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum Roots
variable {T K B G : Type}

/-- An element acting only on the paired block. Its determinant on the
paired orthogonal lines is one. -/
def pairMove (K : Type) (g : H T) : SignedPerm (Axis T K) :=
  blocks (g.val,1)

theorem pairMove_even [Fintype T] [Fintype K] (g : H T) : parity (pairMove K g) = 1 := by
  rw [pairMove,blocks_parity,map_one,mul_one]
  exact mem_even.mp (H_le g.property)

theorem relabel (e : B ⊕ G ≃ Axis T K) (v w : SignedPerm (Axis T K)) :
    colors e v = colors e w ↔ ∃ x : Cross B G, v * block e x = w := by
  constructor
  · intro h
    have he : Wreath.Fixes (coloring e) (v⁻¹ * w).π := by
      intro j
      exact (congrFun h (w.π j)).trans (colors_image e w j)
    obtain ⟨x,hx⟩ := (block_range _ _).mpr he
    exact ⟨x,by rw [hx,mul_inv_cancel_left]⟩
  · rintro ⟨x,rfl⟩
    funext i
    obtain ⟨j,rfl⟩ := (v * block e x).π.surjective i
    rw [colors_image,mul_perm,Perm.mul_apply,colors_image]
    exact block_fixes e x j

variable [Fintype B] [Fintype G] [Fintype T] [Fintype K]

theorem transitive (e : B ⊕ G ≃ Axis T K) (v w : SignedPerm (Axis T K))
    (hv : Good (colors e v)) (hw : Good (colors e w)) :
    ∃ (p : H T) (x : Cross B G), v * block e x = pairMove K p * w := by
  obtain ⟨p,hp⟩ := pair_match e v w hv hw
  refine ⟨p,(relabel e v _).mp ?_⟩
  funext i
  obtain ⟨j,rfl⟩ := (pairMove K p).π.surjective i
  have h : colors e (pairMove K p * w) ((pairMove K p).π j) = colors e w j := by
    obtain ⟨l,rfl⟩ := w.π.surjective j
    rw [← Perm.mul_apply,← mul_perm,colors_image,colors_image]
  rw [h]
  rcases j with z|k
  · change colors e v (inl (p.val.π z)) = _
    rw [pair_color hv,pair_color hw,pair_index,hp]
  · exact (hv.2 k).trans (hw.2 k).symm

theorem transitive_D (e : B ⊕ G ≃ Axis T K) (v w : SignedPerm (Axis T K))
    (hv : Good (colors e v)) (hw : Good (colors e w)) (he : parity v = parity w) :
    ∃ (p : H T) (x : Wreath.joint B G), v * block e x.val = pairMove K p * w := by
  obtain ⟨p,x,hx⟩ := transitive e v w hv hw
  refine ⟨p,⟨x,?_⟩,hx⟩
  have ha := congrArg parity hx
  rw [map_mul,map_mul,pairMove_even,one_mul,he] at ha
  have h₀ := (mul_eq_left₀ (IsUnit.ne_zero ((Group.isUnit w).map parity))).mp ha
  change parity (rename e (blocks x)) = 1 at h₀
  rw [parity_rename] at h₀
  exact h₀

end BMSZ.Counting.CartanQ
