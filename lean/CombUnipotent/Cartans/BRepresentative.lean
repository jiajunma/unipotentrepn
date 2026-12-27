import CombUnipotent.Cartans.BAction

/-! # Canonical representatives at the type B Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

variable {I J U V L T A S R : Type}

/-- Split coordinates are ordered by the two characters on the bad part,
then by the half-integral part. The latter have trivial sign at this point. -/
def baseSplit (U V L : Type) : Split ((U ⊕ V) ⊕ L) :=
  Sum.elim (Sum.elim (fun _ ↦ ⟨false,false⟩) (fun _ ↦ ⟨false,true⟩))
    (fun _ ↦ ⟨true,false⟩)

/-- The representative of Counting §8.2, in coordinates adapted to the blocks. -/
def base (I J U V L : Type) : Assignment (I ⊕ J) ((U ⊕ V) ⊕ L) where
  pairs := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  split := baseSplit U V L

def Assignment.reindex (x : Assignment T A) (p : I ≃ T) (q : J ≃ A) : Assignment I J :=
  ⟨x.pairs ∘ p, x.split ∘ q⟩

theorem occurrences_reindex [Fintype T] [Fintype I] (x : T → A) (e : I ≃ T) :
    occurrences (x ∘ e) = occurrences x := by
  funext i
  exact Fintype.card_congr (subtypeEquiv e fun _ ↦ Iff.rfl)

theorem occurrences_eq [Fintype T] [DecidableEq A] (x : T → A) (a : A) :
    occurrences x a = ∑ i, if x i = a then 1 else 0 := by
  unfold occurrences
  rw [sum_boole,Nat.cast_id,Fintype.card_subtype]

namespace Assignment
variable [Fintype T] [Fintype A] (x : Assignment T A)

/-- Numbers of integral split slots with the two possible characters. -/
def c := occurrences x.colors (some false)
def d := occurrences x.colors (some true)
def t₁ := occurrences x.pairs false
def t₂ := occurrences x.pairs true
def a' := occurrences x.colors none
def badCount := 2*x.t₁ + x.c + x.d

omit [Fintype A] in
theorem complex_count : x.t₁ + x.t₂ = Fintype.card T := by
  rw [← occurrences_total x.pairs,Fintype.sum_bool,add_comm]
  rfl

omit [Fintype T] in
theorem split_count : x.c + x.d + x.a' = Fintype.card A := by
  rw [← occurrences_total x.colors,Fintype.sum_option,Fintype.sum_bool,add_comm,add_comm x.c]
  rfl

theorem allowed : Range x.badCount (Fintype.card T) (Fintype.card A) x.c x.d := by
  have := x.complex_count
  have := x.split_count
  unfold Range Printed badCount
  omega

theorem badCount_smul (g : RealWeyl T A S R) : (g • x).badCount = x.badCount := by
  obtain ⟨hp,hq⟩ := (orbit_iff S R x (g • x)).mp ⟨g,rfl⟩
  unfold badCount t₁ c d
  rw [hp,hq]

variable [Fintype I] [Fintype J]

theorem reindex_counts (p : I ≃ T) (q : J ≃ A) :
    (x.reindex p q).t₁ = x.t₁ ∧ (x.reindex p q).c = x.c ∧ (x.reindex p q).d = x.d := by
  have h : (x.reindex p q).colors = x.colors ∘ q := rfl
  simp [c,d,t₁,h,show (x.reindex p q).pairs = x.pairs ∘ p from rfl,occurrences_reindex]

variable (I J U V L : Type) [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype L]
theorem base_counts :
    (base I J U V L).t₁ = Fintype.card I ∧
    (base I J U V L).c = Fintype.card U ∧
    (base I J U V L).d = Fintype.card V := by
  simp only [t₁,c,d,occurrences_eq,Fintype.sum_sum_type]
  simp [base,baseSplit,colors,SplitSlot.color]

end Assignment

end BMSZ.Counting.CartanB
