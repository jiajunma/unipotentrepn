import CombUnipotent.CountingProof.CartanReal
import CombUnipotent.CountingProof.CartanBranch

/-! # The sign on positive imaginary roots in (4.6) -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

namespace Quaternionic

def difference (i : I) (a : Doubled I → ℂ) : ℂ := a (i,false) - a (i,true)

theorem imaginary_difference (i : I) : Imaginary (difference i) := by
  intro a
  simp [difference,bar]

def pull (g : SignedPerm (Doubled I)) (a : Doubled I → ℂ) (j : Doubled I) :=
  g.ε j * a (g.π j)

def image (g : H I) (i : I) := (g.val.π (i,false)).1

def bitSign (b : Bool) : ℂ := if b then -1 else 1

def direction (g : H I) (i : I) : ℂ :=
  bitSign (g.val.π (i,false)).2 * g.val.ε (i,false)

theorem direction_sign (g : H I) (i : I) : direction g i = 1 ∨ direction g i = -1 := by
  rcases g.val.signs (i,false) with he|he <;> unfold direction bitSign <;> rw [he] <;> split <;> simp

theorem action_difference (g : H I) (i : I) (a : Doubled I → ℂ) :
    difference i (pull g.val a) = direction g i * difference (image g i) a := by
  obtain ⟨p,hp⟩ := (mem_H.mp g.prop).1
  have he : g.val.π (i,true) = (image g i,!(g.val.π (i,false)).2) :=
    Prod.ext ((hp (i,true)).trans (hp (i,false)).symm) (other_bit g i)
  have hs : g.val.ε (i,true) = g.val.ε (i,false) := (mem_H.mp g.prop).2 _
  unfold difference pull direction
  rw [he,hs]
  unfold image
  rcases g.val.π (i,false) with ⟨j,_|_⟩ <;> simp [bitSign] <;> ring

/-- The reflection in e_(i,0) - e_(i,1) exchanges the letters. -/
def reflect [DecidableEq I] (i : I) : H I := by
  refine ⟨permute (Equiv.swap (i,false) (i,true)),⟨1,?_⟩,fun _ ↦ rfl⟩
  rintro ⟨j,b⟩
  rw [permute_perm]
  by_cases he : j = i
  · subst j; cases b <;> simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [he]) (by simp [he])]
    rfl

theorem direction_reflect [DecidableEq I] (i j : I) :
    direction (reflect i) j = if j = i then -1 else 1 := by
  by_cases he : j = i
  · subst j; simp [direction,bitSign,reflect]
  · simp only [direction,reflect,permute_perm,permute_sign]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [he]) (by simp [he]),ite_eq_right he]
    simp [bitSign]

theorem direction_mul [DecidableEq I] (g : H I) (i j : I) :
    direction (g * reflect i) j = direction g j * (if j = i then -1 else 1) := by
  simp only [direction,Subgroup.coe_mul,mul_sign,mul_perm,reflect,permute_perm,permute_sign,
    mul_one,Perm.mul_apply]
  by_cases he : j = i
  · subst j
    have hs : g.val.ε (i,true) = g.val.ε (i,false) := (mem_H.mp g.prop).2 _
    rw [Equiv.swap_apply_left,other_bit,hs,ite_eq_left rfl]
    cases (g.val.π (i,false)).2 <;> simp [bitSign]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [he]) (by simp [he]),ite_eq_right he,mul_one]

variable [Fintype I]

theorem sign_product (g : H I) : etaStar g = ∏ i, direction g i :=
  etaStar_apply g

theorem reflection_sign [DecidableEq I] (i : I) : etaStar (reflect i) = -1 := by
  simp [sign_product,direction_reflect]

theorem preserve_sign (g : H I) (h : ∀ i, direction g i = 1) : etaStar g = 1 := by
  simp [sign_product,h]

end Quaternionic

end BMSZ.Counting.Paired
