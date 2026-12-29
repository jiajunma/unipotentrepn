import CombUnipotent.Symmetric.MarkedIndexChart

/-! # The two tests on maps from the weight coset in Counting Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ)
variable {Y : Type*} (T : (lattice B a).Q → Y → Y → Prop)
  (D : (flag B a).Weight → Y → Prop)

/-- The first test uses a lattice translation and the original and translated
values. The second uses the actual weight, including its origin. -/
def CosetFamily (Γ : WeightCoset B a w → Y) : Prop :=
  (∀ z b, T b (Γ z) (Γ (cosetStep B a w z b))) ∧ ∀ z, D z.val (Γ z)

def GridFamily (γ : (Fin n → ℤ) → Y) : Prop :=
  (∀ ν β, T (latticeEquiv B a β) (γ ν) (γ (ν + β))) ∧
  ∀ ν, D (xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ)))) (γ ν)

theorem cosetFamily_iff (Γ : WeightCoset B a w → Y) :
    CosetFamily B a w T D Γ ↔ GridFamily B a w T D (fun ν ↦ Γ (cosetChart B a w ν)) := by
  unfold CosetFamily GridFamily
  apply and_congr
  · exact index_tensor_iff (cosetChart B a w) (latticeEquiv B a).toEquiv
      (cosetStep B a w) (cosetChart_add B a w) T Γ
  · have h := index_condition_iff (cosetChart B a w) (fun z y ↦ D z.val y) Γ
    simpa only [cosetChart_functional] using h

def cosetFamilyEquiv :
    {Γ // CosetFamily B a w T D Γ} ≃ {γ // GridFamily B a w T D γ} :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (cosetChart B a w).symm (Equiv.refl Y))
    (cosetFamily_iff B a w T D)

theorem cosetFamilyEquiv_apply (Γ : {Γ // CosetFamily B a w T D Γ}) (ν : Fin n → ℤ) :
    (cosetFamilyEquiv B a w T D Γ).val ν = Γ.val (cosetChart B a w ν) := rfl

theorem cosetFamilyEquiv_symm (γ : {γ // GridFamily B a w T D γ}) (z : WeightCoset B a w) :
    ((cosetFamilyEquiv B a w T D).symm γ).val z = γ.val ((cosetChart B a w).symm z) := rfl

/-- Shift the labelling of a family when the chosen origin changes. -/
theorem gridFamily_origin (b : Fin n → ℤ) (γ : (Fin n → ℤ) → Y) :
    GridFamily B a (translateWeight w b) T D (fun ν ↦ γ (b + ν)) ↔
      GridFamily B a w T D γ := by
  have h (ν : Fin n → ℤ) :
      (xiDual B a (abstractWeight
        (fun i ↦ (translateWeight w b i : ℂ) / 2 + (ν i : ℂ)))) =
      xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + ((b + ν) i : ℂ))) := by
    rw [← cosetChart_functional, ← cosetChart_functional, cosetChart_origin]
  constructor
  · rintro ⟨ht, hd⟩
    constructor
    · intro ν β
      simpa only [← add_assoc, add_sub_cancel] using ht (ν - b) β
    · intro ν
      simpa only [h, add_sub_cancel] using hd (ν - b)
  · rintro ⟨ht, hd⟩
    constructor
    · intro ν β
      simpa only [← add_assoc] using ht (b + ν) β
    · intro ν
      rw [h]
      exact hd (b + ν)

end BMSZ.Counting.Symmetric.Marked.Cartan
