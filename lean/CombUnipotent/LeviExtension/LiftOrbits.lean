import CombUnipotent.LeviExtension.LiftCompact

/-! # Adjoining finite sets of homogeneous compact translates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y K : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [Group K] {ρ : K →* End Plane Y}
  {F : ℕ → End ℂ Y}

omit [IsScalarTower ℂ Plane Y] in
theorem finite_translates (ρ : K →* End Plane Y) (x : Y)
    (hx : Module.Finite ℂ (translates ρ x)) :
    ∃ T : Finset Y, (T : Set Y) ⊆ Set.range (fun k ↦ ρ k x) ∧
      translates ρ x ≤ Submodule.span ℂ (T : Set Y) := by
  obtain ⟨B,hB⟩ := Module.Finite.iff_fg.mp hx
  have hb : (B : Set Y) ⊆ Submodule.span ℂ (Set.range (fun k ↦ ρ k x)) :=
    Submodule.span_le.mp hB.le
  obtain ⟨T,ht,e⟩ := Submodule.subset_span_finite_of_subset_span hb
  exact ⟨T,ht,hB.ge.trans (Submodule.span_le.mpr e)⟩

omit [IsScalarTower ℂ Plane Y] in
theorem compact_lifts (hf : ∀ x, Module.Finite ℂ (translates ρ x))
    (hk : ∀ k n x, F n (ρ k x) = ρ k (F n x)) (T : Finset Y)
    (ht : (T : Set Y) ⊆ homogeneous F) :
    ∃ S : Finset Y, T ⊆ S ∧ (S : Set Y) ⊆ homogeneous F ∧
      ∀ k x, x ∈ S → ρ k x ∈ Submodule.span ℂ (S : Set Y) := by
  classical
  choose U hu hs using fun x ↦ finite_translates ρ x (hf x)
  let V := fun x ↦ insert x (U x)
  let S := T.biUnion V
  have ho (x : Y) (hx : x ∈ T) :
      translates ρ x ≤ Submodule.span ℂ (S : Set Y) := by
    refine (hs x).trans (Submodule.span_mono ?_)
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_insert_of_mem hy⟩
  have hr {y : Y} (hy : y ∈ S) : ∃ x ∈ T, ∃ k, ρ k x = y := by
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp hy
    refine ⟨x,hx,?_⟩
    rcases Finset.mem_insert.mp he with rfl|h
    · exact ⟨1,by rw [map_one];rfl⟩
    · exact hu x h
  refine ⟨S,fun x hx ↦ Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_insert_self _ _⟩,?_,?_⟩
  · intro y hy n
    obtain ⟨x,hx,k,rfl⟩ := hr hy
    rw [hk]
    rcases ht hx n with h|h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h,map_zero])
  · intro g y hy
    obtain ⟨x,hx,k,rfl⟩ := hr hy
    exact ho x hx
      (Submodule.subset_span ⟨g*k,congrArg (fun a : End Plane Y ↦ a x) (map_mul ρ g k)⟩)

theorem compact_enlargement {J : Type} {D : J → End Plane Y} {A : Submodule Plane Y}
    (h : Stable ρ A) (hd : ∀ k z, ∃ w, ∀ y, ρ k (D z y) = D w (ρ k y))
    {T : Finset Y} (ht : ∀ k x, x ∈ T → ρ k x ∈ Submodule.span ℂ (T : Set Y)) :
    Stable ρ (enlarge A D T) := by
  apply stable_enlarge h hd
  have hl : Submodule.span ℂ (T : Set Y) ≤ (enlarge A D T).restrictScalars ℂ :=
    Submodule.span_le.mpr lifts_mem
  exact fun k x hx ↦ hl (ht k x hx)

end BMSZ.Theory.LeviExtension.CompactLift
