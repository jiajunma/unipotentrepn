import CombUnipotent.Cartans.MatrixTransfer

/-! # Recover each type D inducing row before any primitive or simple choice -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace EvenReal

open Wreath.TypeD Wreath.TypeD.Lines
attribute [local instance] even_normal

variable (t s r c d : ℕ)

def number (A : Component) : ℕ :=
  if A.S.rank = 2*t+s+r+c+d then
    if 0 < t ∧ s+r+c+d = 0 then 2 else 1
  else 0

/-- The row index counts actual Cartan orientations, independently of which
simple representation will be tested. -/
structure Family (A : Component) (e : A.b.full = false) where
  Z : Type
  [fin : Fintype Z]
  size : Fintype.card Z = number t s r c d A
  axis : Z → SignedPerm (TypeD.Coordinates t s r c d)
  correct (z : Z) : A.S.rank = (listSource t s r c d).rank
  matchRows : Matched id (fun z ↦ (real t s r c d (axis z)).pull (toMatrix e (correct z)).toMonoidHom)
    (rowOf A (listSource t s r c d) (inducing_inj _ _ (sizesD t s r c d)))

attribute [instance] Family.fin

variable {A : Component}

def family (e : A.b.full = false) : Family t s r c d A e := by
  by_cases h : A.S.rank = (listSource t s r c d).rank
  · have hr := h.trans (rank t s r c d)
    by_cases hn : 0 < s+r+c+d
    · refine ⟨Unit,by simp [number,hr]; omega,fun _ ↦ 1,fun _ ↦ h,?_⟩
      rw [row_eq h]
      exact ⟨(transfer (o := fun _ ↦ 1) (unpaired t s r c d hn) e h).matching⟩
    have hs : s = 0 := by omega
    have hr' : r = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    subst s r c d
    by_cases ht : 0 < t
    · let a : SignedPerm (TypeD.Coordinates t 0 0 0 0) := SignedPerm.flip (.inl (⟨0,ht⟩,false))
      have ha : parity a = -1 := by simp [a]
      refine ⟨Bool,by simp [number,hr,ht],Line.axis a,fun _ ↦ h,?_⟩
      rw [row_eq h]
      exact ⟨(transfer (o := Line.axis a) (pairedOnly t a ha) e h).matching⟩
    · obtain rfl : t = 0 := by omega
      refine ⟨Unit,by simp [number,hr],fun _ ↦ 1,fun _ ↦ h,?_⟩
      rw [row_eq h]
      exact ⟨(transfer (o := fun _ ↦ 1) empty e h).matching⟩
  · have hm : A.S.rank ≠ 2*t+s+r+c+d := by rwa [rank] at h
    refine ⟨Empty,by simp [number,hm],Empty.elim,Empty.elim,?_⟩
    rw [rowOf,dite_eq_right h]
    exact (inferInstance : IsEmpty Empty)

variable {t s r c d} {e : A.b.full = false}

def Family.row (F : Family t s r c d A e) (z : F.Z) :=
  (real t s r c d (F.axis z)).pull (toMatrix e (F.correct z)).toMonoidHom

theorem Family.character (F : Family t s r c d A e) (g : factorGroup A) :
    (∑ z, (F.row z).trace g) = sourceTrace A (listSource t s r c d) g := by
  have h := F.matchRows.trace g
  rwa [rowOf_trace] at h

end EvenReal

end BMSZ.Counting.Cartans
