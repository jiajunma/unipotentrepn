import CombUnipotent.CountingProof.WeightCoset
import CombUnipotent.Specht.SignedEmbedding

/-! # All four Weyl groups from coordinate reflections, including ranks zero and one -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

inductive Dynkin where
  | A | B | C | D
  deriving DecidableEq

open Dynkin

/-- The reflection in eᵢ+eⱼ. -/
def plus [DecidableEq I] (i j : I) := permute (swap i j) * SignedPerm.flip i * SignedPerm.flip j

def axes (t : Dynkin) : Prop := t = B ∨ t = C

/-- Both orders of a pair give the same reflection. -/
def Reflection [DecidableEq I] (t : Dynkin) (g : SignedPerm I) : Prop :=
  (∃ i j, i ≠ j ∧ g = permute (swap i j)) ∨
  (t ≠ A ∧ ∃ i j, i ≠ j ∧ g = plus i j) ∨
  (axes t ∧ ∃ i, g = SignedPerm.flip i)

variable [Fintype I]

def weyl (I : Type) [Fintype I] : Dynkin → Subgroup (SignedPerm I)
  | A => permute.range
  | D => even I
  | B | C => ⊤

theorem perm_mem (t : Dynkin) (π : Perm I) : permute π ∈ weyl I t := by
  cases t with
  | A => exact ⟨π,rfl⟩
  | D => exact parity_permute _
  | _ => exact Subgroup.mem_top _

theorem plus_mem [DecidableEq I] {t : Dynkin} (ht : t ≠ A) (i j : I) : plus i j ∈ weyl I t := by
  cases t with
  | A => contradiction
  | D => simp [weyl,plus,mem_even]
  | _ => exact Subgroup.mem_top _

theorem ref_mem [DecidableEq I] {t : Dynkin} {g : SignedPerm I}
    (h : Reflection t g) : g ∈ weyl I t := by
  rcases h with ⟨i,j,_,rfl⟩|⟨ht,i,j,_,rfl⟩|⟨h,i,rfl⟩
  · exact perm_mem t _
  · exact plus_mem ht i j
  · rcases h with rfl|rfl <;> exact Subgroup.mem_top _

omit [Fintype I] in
theorem flip_sq [DecidableEq I] (i : I) : SignedPerm.flip i * SignedPerm.flip i = 1 :=
  SignedPerm.ext rfl (funext fun j ↦ (SignedPerm.flip i).sq j)

variable [DecidableEq I]

theorem contains_perms (K : Subgroup (SignedPerm I)) (t : Dynkin)
    (h : ∀ g, Reflection t g → g ∈ K) (π : Perm I) : permute π ∈ K := by
  induction π using Perm.swap_induction_on with
  | one => exact K.one_mem
  | swap_mul σ i j hij ih =>
    rw [map_mul]
    exact K.mul_mem (h _ (Or.inl ⟨i,j,hij,rfl⟩)) ih

theorem contains_even (K : Subgroup (SignedPerm I)) {t : Dynkin} (ht : t ≠ A)
    (h : ∀ g, Reflection t g → g ∈ K) : even I ≤ K := by
  have hpair (i j : I) : SignedPerm.flip i * SignedPerm.flip j ∈ K := by
    by_cases hij : i = j
    · rw [hij,flip_sq]
      exact K.one_mem
    have hp := h _ (Or.inr (Or.inl ⟨ht,i,j,hij,rfl⟩))
    rw [plus,mul_assoc] at hp
    exact (K.mul_mem_cancel_left (contains_perms K t h _)).mp hp
  have normal (g : SignedPerm I) :
      (parity g = 1 ∧ g ∈ K) ∨ (parity g = -1 ∧ ∃ i, g * SignedPerm.flip i ∈ K) := by
    refine Matching.generated (fun x : SignedPerm I ↦ (parity x = 1 ∧ x ∈ K) ∨
      (parity x = -1 ∧ ∃ i, x * SignedPerm.flip i ∈ K))
      (fun π ↦ Or.inl ⟨parity_permute _,contains_perms K t h π⟩) ?_ g
    rintro x j (⟨he,hx⟩|⟨he,i,hi⟩)
    · exact Or.inr ⟨by simp [he],j,by rwa [mul_assoc,flip_sq,mul_one]⟩
    · left
      refine ⟨by simp [he],?_⟩
      have hh := K.mul_mem hi (hpair i j)
      rwa [← mul_assoc,mul_assoc x,flip_sq,mul_one] at hh
  intro g hg
  rcases normal g with ⟨_,h₁⟩|⟨h₁,_⟩
  · exact h₁
  norm_num [mem_even.mp hg] at h₁

theorem contains_signed (K : Subgroup (SignedPerm I)) {t : Dynkin} (ht : axes t)
    (h : ∀ g, Reflection t g → g ∈ K) (g : SignedPerm I) : g ∈ K := by
  refine Matching.generated _ (contains_perms K t h) ?_ g
  exact fun _ i hg ↦ K.mul_mem hg (h _ (Or.inr (Or.inr ⟨ht,i,rfl⟩)))

/-- Generation as a subgroup of the actual group of signed permutations. -/
theorem eq_6_10 (t : Dynkin) :
    Subgroup.closure {g : SignedPerm I | Reflection t g} = weyl I t := by
  apply le_antisymm ((Subgroup.closure_le _).mpr fun _ hg ↦ ref_mem hg)
  let K := Subgroup.closure {g : SignedPerm I | Reflection t g}
  have h : ∀ g, Reflection t g → g ∈ K := fun _ hg ↦ Subgroup.subset_closure hg
  cases t with
  | A =>
    rintro _ ⟨π,rfl⟩
    exact contains_perms K A h π
  | D => exact contains_even K (by decide : D ≠ A) h
  | B => exact fun g _ ↦ contains_signed K (Or.inl rfl) h g
  | C => exact fun g _ ↦ contains_signed K (Or.inr rfl) h g

end BMSZ.Counting.Roots
