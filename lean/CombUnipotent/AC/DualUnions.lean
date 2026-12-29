import CombUnipotent.Annihilator.CoordinateDimension

/-! # Linear projections of sets in dual spaces and finite unions -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open MvPolynomial DualSpace

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

def ProjectionBounds (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    Prop :=
  (∀ (F : Type) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (u : F →ₗ[ℂ] E) (S : Set (Dual ℂ E)), dim ((fun ξ : Dual ℂ E ↦ ξ.comp u) '' S) ≤ dim S) ∧
  (∀ (F : Type) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (u : F ≃ₗ[ℂ] E) (S : Set (Dual ℂ E)),
    dim ((fun ξ : Dual ℂ E ↦ ξ.comp u.toLinearMap) '' S) = dim S) ∧
  ∀ (ι : Type) (T : ι → Set (Dual ℂ E)), (Set.range T).Finite →
    ∀ d, (∀ i, dim (T i) ≤ d) → dim (⋃ i, T i) ≤ d

theorem pull (u : F →ₗ[ℂ] E) (S : Set (Dual ℂ E)) :
    dim ((fun ξ : Dual ℂ E ↦ ξ.comp u) '' S) ≤ dim S := by
  apply dim_le.mpr
  intro n a ha
  refine (dim_spec S).1 n (u ∘ a) (fun p hp ↦ ha p ?_)
  rintro _ ⟨ξ,hξ,rfl⟩
  exact hp _ hξ

theorem pull_equiv (u : F ≃ₗ[ℂ] E) (S : Set (Dual ℂ E)) :
    dim ((fun ξ : Dual ℂ E ↦ ξ.comp u.toLinearMap) '' S) = dim S := by
  refine le_antisymm (pull _ _) (le_trans (dim_mono ?_) (pull u.symm.toLinearMap _))
  intro ξ hξ
  refine ⟨ξ.comp u.toLinearMap,Set.mem_image_of_mem _ hξ,?_⟩
  ext x
  simp

theorem union (S T : Set (Dual ℂ E)) {d : ℕ} (hs : dim S ≤ d) (ht : dim T ≤ d) :
    dim (S ∪ T) ≤ d := by
  refine dim_le.mpr fun n a h ↦ ?_
  by_contra! hn
  have h₁ : ¬ DualSpace.Dense S a := fun e ↦ hn.not_ge (dim_le.mp hs _ _ e)
  have h₂ : ¬ DualSpace.Dense T a := fun e ↦ hn.not_ge (dim_le.mp ht _ _ e)
  unfold DualSpace.Dense at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨p,hp,hp'⟩ := h₁
  obtain ⟨q,hq,hq'⟩ := h₂
  apply mul_ne_zero hp' hq'
  apply h
  rintro ξ (hx|hx)
  · rw [map_mul,hp ξ hx,zero_mul]
  rw [map_mul,hq ξ hx,mul_zero]

theorem finite_union (U : Set (Set (Dual ℂ E))) (hu : U.Finite) {d : ℕ}
    (h : ∀ S ∈ U, dim S ≤ d) : dim (⋃₀ U) ≤ d := by
  induction U,hu using Set.Finite.induction_on with
  | empty =>
    apply dim_le.mpr
    intro n a ha
    exact (one_ne_zero (ha 1 (by simp))).elim
  | @insert S U _ _ ih =>
    rw [Set.sUnion_insert]
    exact union _ _ (h S (Set.mem_insert _ _))
      (ih fun _ hs ↦ h _ (Set.mem_insert_of_mem _ hs))

theorem range_union {ι : Type} (T : ι → Set (Dual ℂ E)) (ht : (Set.range T).Finite)
    {d : ℕ} (h : ∀ i, dim (T i) ≤ d) : dim (⋃ i, T i) ≤ d := by
  rw [← Set.sUnion_range]
  apply finite_union _ ht
  rintro _ ⟨i,rfl⟩
  exact h i

/-- Issue 206. Only the range of the family needs to be finite. -/
theorem projection_bounds (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    ProjectionBounds E :=
  ⟨fun _ _ _ _ ↦ pull,fun _ _ _ _ ↦ pull_equiv,
    fun _ T ht _ h ↦ range_union T ht h⟩

end BMSZ.AC.ClassicalOrbit
