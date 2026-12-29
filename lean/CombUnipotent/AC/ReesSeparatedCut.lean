import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic

/-! # A separated filtration cuts out each finite subspace
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem finite_cut {X : Type} [AddCommGroup X] [Module ℂ X]
    (F : ℕ → Submodule ℂ X) (hd : Antitone F)
    (hs : ∀ x : X, (∀ n, x ∈ F n) → x = 0)
    (S : Submodule ℂ X) [FiniteDimensional ℂ S] :
  ∃ n, ∀ x ∈ S, x ∈ F n → x = 0 := by
  let f : ℕ →o (Submodule ℂ S)ᵒᵈ :=
    { toFun := fun n => (F n).comap S.subtype
      monotone' := by
        intro n m hnm
        change (F m).comap S.subtype ≤ (F n).comap S.subtype
        intro y hy
        exact hd hnm hy }
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨N, ?_⟩
  intro x hx hxN
  let y : S := ⟨x, hx⟩
  have hy : y ∈ (F N).comap S.subtype := hxN
  apply hs x
  intro m
  rcases le_total N m with h | h
  · have heq : (F N).comap S.subtype = (F m).comap S.subtype :=
      hN m h
    rw [heq] at hy
    exact hy
  · exact hd h hxN

end BMSZ.AC.Rees
