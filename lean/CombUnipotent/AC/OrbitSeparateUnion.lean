import CombUnipotent.AC.OrbitCoordinateLocus

/-! # One function separating a point from a finite union
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

theorem separate_union (x : B →ₐ[k] k) (S : Finset (Set (B →ₐ[k] k)))
  (h : ∀ U ∈ S, ¬ equations U ≤ RingHom.ker x.toRingHom) :
  ∃ b : B, x b ≠ 0 ∧ ∀ U ∈ S, ∀ y ∈ U, y b = 0 := by
  revert h
  induction S using Finset.induction_on with
  | empty =>
      intro h
      refine ⟨1, ?_, ?_⟩
      · simpa using (one_ne_zero : (1 : k) ≠ 0)
      · intro U hU
        simp at hU
  | insert U S hUS ih =>
      intro h
      have hU : ¬ equations U ≤ RingHom.ker x.toRingHom :=
        h U (Finset.mem_insert_self U S)
      have hS : ∀ V ∈ S, ¬ equations V ≤ RingHom.ker x.toRingHom := by
        intro V hV
        exact h V (Finset.mem_insert_of_mem hV)
      obtain ⟨b, hxb, hb⟩ := ih hS
      have hex : ∃ a ∈ equations U, a ∉ RingHom.ker x.toRingHom := by
        by_contra hcon
        apply hU
        intro a ha
        by_contra hker
        exact hcon ⟨a, ha, hker⟩
      obtain ⟨a, ha_eq, ha_ker⟩ := hex
      rw [mem_equations] at ha_eq
      have hxa : x a ≠ 0 := by
        exact ha_ker
      refine ⟨a * b, ?_, ?_⟩
      · rw [map_mul]
        exact mul_ne_zero hxa hxb
      · intro V hV y hy
        rw [map_mul]
        rcases Finset.mem_insert.mp hV with rfl | hVS
        · have hya : y a = 0 := by
            apply ha_eq
            exact hy
          rw [hya, zero_mul]
        · rw [hb V hVS y hy, mul_zero]

end BMSZ.AC.Orbit
