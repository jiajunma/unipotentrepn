import CombUnipotent.CountingProof.NeutralParity

/-! # Restriction to rows of fixed parity is injective
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open BMSZ.Orbit
open scoped Classical

theorem restrict_rows_injective {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Triple V) {xs : DualPart} (u : V ≃ₗ[ℂ] Strings xs) (hu : Intertwines A (strings xs) u.toLinearMap) (hp : ∀ d ∈ xs, 0 < d) (p : ℕ) :
  Function.Injective (fun (x : ↥(paritySum A p)) (j : {i : Fin xs.length // xs.get i % 2 = p}) ↦ u x.val j.val) := by
  intro x y hxy
  apply Subtype.ext
  apply u.injective
  funext j
  by_cases h : xs.get j % 2 = p
  · exact congrFun hxy ⟨j, h⟩
  · have hx := (parity_mem_iff (A := A) (u := u) hu hp p _).mp x.property j h
    have hy := (parity_mem_iff (A := A) (u := u) hu hp p _).mp y.property j h
    exact hx.trans hy.symm

end BMSZ.Counting.Neutral
