import CombUnipotent.CountingProof.EvenRowCard
import CombUnipotent.CountingProof.ParityInjection
import CombUnipotent.CountingProof.ParitySurjection

/-! # The even strings in any triple have even total dimension
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem parity_size (A : Triple V) : finrank ℂ (paritySum A 0) % 2 = 0 := by
  obtain ⟨xs, hs, hp, hc⟩ := rows_for_triple A
  obtain ⟨u, he, -, hf⟩ := triple_strings A hs hc
  let L : (paritySum A 0) →ₗ[ℂ]
      ((j : {i : Fin xs.length // xs.get i % 2 = 0}) → Fin (xs.get j.val) → ℂ) :=
    { toFun := fun x j ↦ u x.val j.val
      map_add' := fun x y ↦ by
        funext j
        change u (x.val + y.val) j.val = u x.val j.val + u y.val j.val
        rw [map_add]
        rfl
      map_smul' := fun c x ↦ by
        funext j
        change u (c • x.val) j.val = c • u x.val j.val
        rw [map_smul]
        rfl }
  have h : Function.Bijective L :=
    ⟨restrict_rows_injective A u ⟨he, hf⟩ hp 0, restrict_rows_surjective A u ⟨he, hf⟩ hp 0⟩
  rw [(LinearEquiv.ofBijective L h).finrank_eq]
  exact Nat.mod_eq_zero_of_dvd (even_rows_size xs)

end BMSZ.Counting.Neutral
