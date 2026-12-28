import CombUnipotent.Theory.SiegelFrobeniusProduct

/-! # An intrinsic compact-type criterion on the normalized principal series -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests

def Stable (M : Submodule ℂ (Space P)) : Prop :=
  IsClosed (M : Set (Space P)) ∧ ∀ g x, x ∈ M → act P g x ∈ M

def Minimal (M : Submodule ℂ (Space P)) : Prop :=
  ∀ N : Submodule ℂ (Space P), Stable P N → N ≤ M → N = ⊥ ∨ N = M

def Occurs (M : Submodule ℂ (Space P)) (j : Cases s xs) : Prop :=
  ∃ y ∈ M, y ≠ 0 ∧ ∀ a : R.native.K, act P a.val y = weight F j a • y

/-- No simple subrepresentation of the principal series contains
two of the test characters, with their listed multiplicities. -/
def Separate : Prop := ∀ M, Stable P M → Minimal P M →
  ∀ i j, Occurs P M i → Occurs P M j → i = j

/-- Any closed invariant subspace with all the test characters is the whole space. -/
def Generate : Prop := ∀ M, Stable P M → (∀ i, Occurs P M i) → M = ⊤

/-- The closed-image theorem on individual intertwiners. -/
def Closed : Prop :=
  ∀ j, ∀ e : F.space j →L[ℂ] Space P, (∀ g x, e (F.action j g x) = act P g (e x)) →
    IsClosed (e.range : Set (Space P))

/-- The closed-image theorem on intertwiners from a finite product. -/
def ClosedSum : Prop :=
  ∀ e : (∀ j, F.space j) →L[ℂ] Space P, (∀ g x, e (piAct F.action g x) = act P g (e x)) →
    IsClosed (e.range : Set (Space P))

namespace Copy
variable {P i} (e : Copy P i)

theorem stable (h : Closed P) : Stable P e.map.range := by
  refine ⟨h i e.map e.equivariant,?_⟩
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,e.equivariant g x⟩

theorem minimal : Minimal P e.map.range := by
  intro N hN h
  let S := N.comap e.map.toLinearMap
  have hs : IsClosed (S : Set (F.space i)) := hN.1.preimage e.map.continuous
  have hi (g x) (hx : x ∈ S) : F.action i g x ∈ S := by
    change e.map _ ∈ N
    rw [e.equivariant]
    exact hN.2 _ _ hx
  have he : Submodule.map e.map.toLinearMap S = N :=
    (Submodule.map_comap_eq _ _).trans (inf_eq_right.mpr h)
  rcases simple F i S hs hi with ht|ht
  · left
    rw [← he,ht,Submodule.map_bot]
  right
  rw [← he,ht,Submodule.map_top]

theorem nonzero : e.map (SiegelRankOne.vector F i) ≠ 0 := by
  intro h
  apply e.detects
  rw [h,map_zero]
  rfl

theorem occurs : Occurs P e.map.range i := by
  refine ⟨e.map (SiegelRankOne.vector F i),⟨_,rfl⟩,e.nonzero,fun a ↦ ?_⟩
  rw [← e.equivariant,vector,map_smul]

end Copy

end BMSZ.Theory.SiegelFrobenius
