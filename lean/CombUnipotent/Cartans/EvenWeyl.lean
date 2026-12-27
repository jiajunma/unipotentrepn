import CombUnipotent.Cartans.EvenPeriods

/-! # The two compact blocks and the determinant-one normalizer -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum Roots
variable {T A : Type} {t s r : ℕ}

abbrev Normal (T A : Type) (s r : ℕ) := RealWeyl T A (Fin s) (Fin r)

/-- Keep both signatures in the acting group. Merge the planes only on the coordinate side. -/
def compactMap : Normal T A s r →* Normal T A (s+r) 0 where
  toFun w := ((w.1.1,block finSumFinEquiv (w.1.2,w.2)),1)
  map_one' := by
    change ((1, block finSumFinEquiv 1),1) = _
    rw [map_one]
    rfl
  map_mul' w z := by
    simp only [Prod.fst_mul,Prod.snd_mul,← Prod.mk_mul_mk,map_mul]
    exact Prod.ext rfl (one_mul _).symm

theorem compactMap_injective :
    Function.Injective (compactMap (T := T) (A := A) (s := s) (r := r)) := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,f⟩,g⟩ h
  have he : block finSumFinEquiv (b,c) = block finSumFinEquiv (f,g) :=
    congrArg (fun z ↦ z.1.2) h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (block_inj _ he)
  exact congrArg (fun x ↦ ((x,b),c)) (congrArg (fun z ↦ z.1.1) h)

def incl : Normal T A s r →* SignedPerm (Space T A (s+r)) := realIncl.comp compactMap

theorem incl_injective : Function.Injective (incl (T := T) (A := A) (s := s) (r := r)) :=
  realIncl_injective.comp compactMap_injective

theorem preserves (w : Normal T A s r) (x : Assignment T A) (i : Space T A (s+r)) :
    goodAt false (w • x) ((incl w).π i) = goodAt false x i := by
  rcases i with ⟨t,b⟩|(j|a)
  · exact congrArg (· == false) (Assignment.goodAt_image (compactMap w) x (inl (t,b)))
  · rfl
  · exact congrArg (· == false) (Assignment.goodAt_image (compactMap w) x (inr (inr a)))

variable [Fintype T] [Fintype A]

theorem det_incl (w : Normal T A s r) : parity (incl w) = parity (realIncl w) := by
  change parity (blocks (_,blocks (blocks (rename finSumFinEquiv (blocks (w.1.2,w.2)),1),_))) =
    parity (blocks (_,blocks (blocks (w.1.2,w.2),_)))
  simp only [blocks_parity,parity_rename,map_one,mul_one]
  rfl

abbrev proper (T A : Type) [Fintype T] [Fintype A] (s r : ℕ) :=
  (even _).comap (incl (T := T) (A := A) (s := s) (r := r))

/-- Compare with the normalizer quotient computed from the real matrices. -/
def toMatrix : Normal (Fin t) A s r ≃* TypeD.Normalizer t s r A where
  toFun w := (w.1.1.1,((w.1.2,w.2),w.1.1.2))
  invFun w := (((w.1,w.2.2),w.2.1.1),w.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem proper_iff (w : Normal (Fin t) A s r) :
    w ∈ proper _ _ _ _ ↔ toMatrix w ∈ realWeyl t s r A := by
  change parity (incl w) = 1 ↔ parity (realIncl w) = 1
  rw [det_incl]

end BMSZ.Counting.CartanD
