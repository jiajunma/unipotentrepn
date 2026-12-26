import CombUnipotent.CountingProof.RootBlocks

/-! # Coroot integrality in a half-integral character and its parity blocks -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

/-- Twice the pairing with the coroot on a coordinate axis.
The formula is used only when there are axis roots. -/
def axis (t : Dynkin) (x : ℤ) := if t = B then 2*x else x

/-- On a single parity block only the long roots of C can drop out. -/
def effective (t : Dynkin) (p : ℕ) : Dynkin := if t = C ∧ p%2 = 1 then D else t

theorem eff_A (t : Dynkin) (p : ℕ) : effective t p ≠ A ↔ t ≠ A := by
  unfold effective
  split <;> simp_all

theorem eff_axes {x : ℤ} {p : ℕ} (hx : x%2 = p) (t : Dynkin) :
    axes (effective t p) ↔ axes t ∧ axis t x % 2 = 0 := by
  cases t <;> simp [axes,effective,axis]
  split_ifs <;> simp_all <;> omega

variable [DecidableEq I] [DecidableEq J]

def Integral (t : Dynkin) (x : I → ℤ) (g : SignedPerm I) : Prop :=
  (∃ i j, i ≠ j ∧ (x i - x j)%2 = 0 ∧ g = permute (swap i j)) ∨
  (t ≠ A ∧ ∃ i j, i ≠ j ∧ (x i + x j)%2 = 0 ∧ g = plus i j) ∨
  (axes t ∧ ∃ i, axis t (x i)%2 = 0 ∧ g = SignedPerm.flip i)

variable {p q : ℕ} {x : I → ℤ} {y : J → ℤ}

theorem uniform (t : Dynkin) (hx : Coset p x) (g : SignedPerm I) :
    Integral t x g ↔ Reflection (effective t p) g := by
  have hd (i j) : (x i - x j) % 2 = 0 := by have := hx i; have := hx j; omega
  have hs (i j) : (x i + x j) % 2 = 0 := by have := hx i; have := hx j; omega
  simp only [Integral,Reflection,hd,hs,true_and,eff_A]
  apply or_congr_right
  apply or_congr_right
  exact ⟨fun ⟨ht,i,hi,h⟩ ↦ ⟨(eff_axes (hx i) t).mpr ⟨ht,hi⟩,i,h⟩,fun ⟨ht,i,h⟩ ↦
    let e := (eff_axes (hx i) t).mp ht
    ⟨e.1,i,e.2,h⟩⟩

def fromBlock {K : Type} (f : SignedPerm I →* SignedPerm K)
    (t : Dynkin) (x : I → ℤ) (g : SignedPerm K) := ∃ a, Integral t x a ∧ f a = g

theorem to_left {t : Dynkin} {g : SignedPerm I} (hg : Integral t x g) :
    Integral t (Sum.elim x y) (left J g) := by
  rcases hg with ⟨i,j,hij,h,rfl⟩|⟨ht,i,j,hij,h,rfl⟩|⟨ht,i,h,rfl⟩
  · exact Or.inl ⟨inl i,inl j,fun e ↦ hij (inl.inj e),h,left_swap i j⟩
  · exact Or.inr (Or.inl ⟨ht,inl i,inl j,fun e ↦ hij (inl.inj e),h,left_plus i j⟩)
  · exact Or.inr (Or.inr ⟨ht,inl i,h,left_flip i⟩)

theorem to_right {t : Dynkin} {g : SignedPerm J} (hg : Integral t y g) :
    Integral t (Sum.elim x y) (right I g) := by
  rcases hg with ⟨i,j,hij,h,rfl⟩|⟨ht,i,j,hij,h,rfl⟩|⟨ht,i,h,rfl⟩
  · exact Or.inl ⟨inr i,inr j,fun e ↦ hij (inr.inj e),h,right_swap i j⟩
  · exact Or.inr (Or.inl ⟨ht,inr i,inr j,fun e ↦ hij (inr.inj e),h,right_plus i j⟩)
  · exact Or.inr (Or.inr ⟨ht,inr i,h,right_flip i⟩)

/-- No mixed pair is integral, even for an arbitrarily large negative pairing. -/
theorem integral_split (t : Dynkin) (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q)
    (g : SignedPerm (I ⊕ J)) :
    Integral t (Sum.elim x y) g ↔ fromBlock (left J) t x g ∨ fromBlock (right I) t y g := by
  constructor
  · rintro (⟨i,j,hij,h,rfl⟩|⟨ht,i,j,hij,h,rfl⟩|⟨ht,i,h,rfl⟩)
    · rcases i with i|i <;> rcases j with j|j
      · exact Or.inl ⟨_,Or.inl ⟨i,j,ne_of_apply_ne inl hij,h,rfl⟩,left_swap i j⟩
      · simp at h; have := hx i; have := hy j; omega
      · simp at h; have := hy i; have := hx j; omega
      · exact Or.inr ⟨_,Or.inl ⟨i,j,ne_of_apply_ne inr hij,h,rfl⟩,right_swap i j⟩
    · rcases i with i|i <;> rcases j with j|j
      · exact Or.inl ⟨_,Or.inr (Or.inl ⟨ht,i,j,ne_of_apply_ne inl hij,h,rfl⟩),left_plus i j⟩
      · simp at h; have := hx i; have := hy j; omega
      · simp at h; have := hy i; have := hx j; omega
      · exact Or.inr ⟨_,Or.inr (Or.inl ⟨ht,i,j,ne_of_apply_ne inr hij,h,rfl⟩),right_plus i j⟩
    · rcases i with i|i
      · exact Or.inl ⟨_,Or.inr (Or.inr ⟨ht,i,h,rfl⟩),left_flip i⟩
      · exact Or.inr ⟨_,Or.inr (Or.inr ⟨ht,i,h,rfl⟩),right_flip i⟩
  · rintro (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
    · exact to_left ha
    · exact to_right ha

end BMSZ.Counting.Roots
