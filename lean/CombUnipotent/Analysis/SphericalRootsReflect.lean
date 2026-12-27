import CombUnipotent.Analysis.SphericalRootsSum

/-! # Inversion sums for arbitrary multiplicities and arbitrary test functions -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Inventory
open RootDensity

variable {R : Signature} (F : Forms R.rank → ℤ)
  (g : Coord R.rank → Coord R.rank) (P : Simple R)

def root := fun t ↦ P.α (g t)

theorem reflect (P : Simple R) :
    tally R F (P.reflect ∘ g) - tally R F g =
      (P.m:ℤ) * (F (-root g P) - F (root g P)) +
      (P.n:ℤ) * (F (-(2 * root g P)) - F (2 * root g P)) := by
  rw [tally_eq,tally_eq]
  cases P with
  | edge i j h =>
    have hij : i ≠ j := by omega
    have he : rows ((Simple.edge (R := R) i j h).reflect ∘ g) = rows g ∘ Equiv.swap i j := by
      funext a t
      by_cases ha : a = i
      · subst a
        simp [rows,Simple.reflect,Simple.α,Simple.v,point,hij]
      by_cases hb : a = j
      · subst a
        simp [rows,Simple.reflect,Simple.α,Simple.v,point,hij.symm]
      simp [rows,Simple.reflect,Simple.v,point,ha,hb,
        Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [he,score_swap R F _ i j h,Simple.n,Nat.cast_zero,zero_mul,add_zero]
    rfl
    simp
  | fork i j h last hs hl =>
    have hij : i ≠ j := by omega
    let x := Function.update (rows g) j (-(rows g j))
    let y := x ∘ Equiv.swap i j
    have he : rows ((Simple.fork (R := R) i j h last hs hl).reflect ∘ g) =
        Function.update y j (-y j) := by
      funext a t
      by_cases ha : a = i
      · subst a
        simp [rows,Simple.reflect,Simple.α,Simple.v,point,hij,
          y,x,Function.update_of_ne]
      by_cases hb : a = j
      · subst a
        simp [rows,Simple.reflect,Simple.α,Simple.v,point,hij,hij.symm,
          y,x,Function.update_of_ne]
      simp [rows,Simple.reflect,Simple.v,point,ha,hb,y,x,Function.update_of_ne,
        Equiv.swap_apply_of_ne_of_ne ha hb]
    have hv (v : Table R.rank) :
        score R F (Function.update v j (-v j)) = score R F v := by
      apply sub_eq_zero.mp
      simp [score_flip R F v j last,hs,hl]
    have hi : x i - x j = rows g i + rows g j := by
      simp [x,Function.update_of_ne hij]
    rw [he,hv,← hv (rows g),show y = x ∘ Equiv.swap i j from rfl,score_swap R F x i j h,hi,
      Simple.n,Nat.cast_zero,zero_mul,add_zero]
    rfl
    simp
  | short i h hs =>
    have he : rows ((Simple.short (R := R) i h hs).reflect ∘ g) =
        Function.update (rows g) i (-rows g i) := by
      funext a t
      by_cases ha : a = i
      · subst a
        simp [rows,Simple.reflect,Simple.α,Simple.v,point]
        ring
      simp [rows,Simple.reflect,Simple.v,point,ha,Function.update_of_ne]
    rw [he,score_flip R F _ i h]
    rfl
  | double i h hs hl =>
    have he : rows ((Simple.double (R := R) i h hs hl).reflect ∘ g) =
        Function.update (rows g) i (-rows g i) := by
      funext a t
      by_cases ha : a = i
      · subst a
        simp [rows,Simple.reflect,Simple.α,Simple.v,point]
        ring
      simp [rows,Simple.reflect,Simple.v,point,ha,Function.update_of_ne]
    rw [he,score_flip R F _ i h,hs,Simple.n,Nat.cast_zero,zero_mul,zero_add,zero_mul,add_zero]
    rfl
    simp

def flip (R : Signature) (F : Forms R.rank → ℤ) (v : Forms R.rank) :=
  if v (height R) < 0 then F (-v) else 0

theorem step (h : 0 < P.α (g (height R))) :
    tally R (flip R F) (P.reflect ∘ g) =
      tally R (flip R F) g + ((P.m:ℤ) * F (root g P) + (P.n:ℤ) * F (2 * root g P)) := by
  have hh : 0 < root g P (height R) := h
  have hf (v : Forms R.rank) (hv : 0 < v (height R)) :
      flip R F (-v) - flip R F v = F v := by
    simp [flip,hv,not_lt.mpr hv.le]
  have he := reflect (flip R F) g P
  rw [hf _ hh,hf _ (by change 0 < 2 * root g P (height R); positivity)] at he
  exact sub_eq_iff_eq_add'.mp he

end BMSZ.Analysis.Positive.ClassicalRoots.Inventory
