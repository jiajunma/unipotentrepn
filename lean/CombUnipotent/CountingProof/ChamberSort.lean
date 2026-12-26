import CombUnipotent.CountingProof.WeylCharacters
import CombUnipotent.CountingProof.CartanStabilizer
import Mathlib.Data.Fin.Tuple.Sort

/-! # Dominant representatives by sorting, with a single parity correction in type D -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Paired
variable {n : ℕ}

/-- Descending order of actual coordinates for A and of absolute values otherwise. -/
def magnitude (x : I → ℤ) (i : I) := ((x i).natAbs : ℤ)
def ordered (x : Fin n → ℤ) := x ∘ Tuple.sortDesc x

theorem sorted (x : Fin n → ℤ) : Antitone (ordered x) := Tuple.antitone_sortDesc _

theorem perm_sends (x : Fin n → ℤ) :
    Sends (permute (Tuple.sortDesc x)⁻¹) x (ordered x) := by
  intro i
  simp [ordered]

theorem sign_sends (x : I → ℤ) : Sends (signOf x) x (magnitude x) := by
  intro i
  change ((magnitude x i : ℤ) : ℂ) = (signOf x).ε i * x i
  rw [sign_weight x i,← mul_assoc,(signOf x).sq,one_mul]
  simp [magnitude]

def reflectAt (j : Fin n) (x : Fin n → ℤ) (i : Fin n) := if i = j then -x i else x i

theorem reflect_sends (j : Fin n) (x : Fin n → ℤ) :
    Sends (SignedPerm.flip j) x (reflectAt j x) := by
  intro i
  by_cases h : i = j <;> simp [reflectAt,SignedPerm.flip,h]

theorem chamber_A (x : Fin n → ℤ) : Chamber A (· < ·) (ordered x) where
  diff h := sorted _ (le_of_lt h)
  add h := (h rfl).elim
  single h := (by simp [axes] at h)

theorem chamber_pos {t : Dynkin} (x : Fin n → ℤ) :
    Chamber t (· < ·) (ordered (magnitude x)) where
  diff h := sorted _ (le_of_lt h)
  add _ _ _ _ := add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  single _ _ := Int.natCast_nonneg _

theorem chamber_last (x : Fin (n+1) → ℤ) :
    Chamber D (· < ·) (reflectAt (Fin.last n) (ordered (magnitude x))) := by
  have h : Chamber D (· < ·) (ordered (magnitude x)) := chamber_pos x
  constructor
  · intro i j hij
    have h₁ := h.diff hij
    have h₂ := h.add (by decide) hij
    have hi := Fin.lt_last_iff_ne_last.mp (lt_of_lt_of_le hij (Fin.le_last j))
    simp only [reflectAt,ite_eq_right hi]
    split <;> omega
  · intro _ i j hij
    have h₁ := h.diff hij
    have h₂ := h.add (by decide) hij
    have hi := Fin.lt_last_iff_ne_last.mp (lt_of_lt_of_le hij (Fin.le_last j))
    simp only [reflectAt,ite_eq_right hi]
    split <;> omega
  · simp [axes]

def adjust (x : Fin n → ℤ) : Fin n → ℤ :=
  match n, x with
  | 0, a => a
  | k+1, a => reflectAt (Fin.last k) a

def representative (t : Dynkin) (x : Fin n → ℤ) : Fin n → ℤ :=
  if t = A then ordered x else
  if t = D ∧ parity (signOf x) ≠ 1 then adjust (ordered (magnitude x))
  else ordered (magnitude x)

theorem representative_chamber (t : Dynkin) (x : Fin n → ℤ) :
    Chamber t (· < ·) (representative t x) := by
  unfold representative
  split
  · next h => subst t; exact chamber_A x
  split
  · next h =>
    obtain ⟨rfl,_⟩ := h
    cases n with
    | zero => exact chamber_pos x
    | succ k => exact chamber_last x
  exact chamber_pos x

theorem representative_conjugate (t : Dynkin) (x : Fin n → ℤ) :
    Conjugate t x (representative t x) := by
  let g := permute (Tuple.sortDesc (magnitude x))⁻¹ * signOf x
  have hg : Sends g x (ordered (magnitude x)) := (perm_sends _).mul (sign_sends x)
  have hp : parity g = parity (signOf x) := by simp [g]
  unfold representative
  split
  · exact ⟨_,perm_mem _ _,perm_sends x⟩
  next ht =>
    split
    · next h =>
      obtain ⟨rfl,h⟩ := h
      cases n with
      | zero => exact (h (trivial_parity _)).elim
      | succ k =>
        refine ⟨_,?_,(reflect_sends (Fin.last k) _).mul hg⟩
        have he : parity (signOf x) = -1 :=
          (mul_self_eq_one_iff.mp (parity_sq _)).resolve_left h
        simp [weyl,mem_even,hp,he]
    · next h =>
      refine ⟨_,?_,hg⟩
      cases t with
      | A => contradiction
      | D => simp_all [weyl,mem_even]
      | _ => exact Subgroup.mem_top _

end BMSZ.Counting.Roots
