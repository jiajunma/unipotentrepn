import CombUnipotent.Orbit.Eigenflag.DifferenceIdeal
import Mathlib.Algebra.BigOperators.Pi

/-! # Testing ideal membership on a finite product -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {B : Type*} [CommRing B] {ι : Type*}

/-- The coordinate tests suffice, also when the product is empty. -/
theorem mem_product_ideal_iff [Finite ι] (I : Ideal (ι → B)) (x : ι → B) :
  x ∈ I ↔ ∀ i, x i ∈ I.map (Pi.evalRingHom (fun _ : ι ↦ B) i) := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · intro hx i
    exact Ideal.mem_map_of_mem (Pi.evalRingHom (fun _ : ι ↦ B) i) hx
  · intro h
    have hs (i : ι) : (Pi.single i (x i) : ι → B) ∈ I := by
      let f := Pi.evalRingHom (fun _ : ι ↦ B) i
      have hf : Function.Surjective f := fun y ↦ ⟨fun _ ↦ y, rfl⟩
      obtain ⟨z, hz, he⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp (h i)
      change z i = x i at he
      have hp : (Pi.single i (1 : B) : ι → B) * z = Pi.single i (x i) := by
        funext j
        rw [Pi.mul_apply]
        by_cases hji : j = i
        · subst j
          rw [Pi.single_eq_same, Pi.single_eq_same, one_mul, he]
        · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, zero_mul]
      exact hp ▸ I.mul_mem_left (Pi.single i (1 : B) : ι → B) hz
    have hm : (∑ i, (Pi.single i (x i) : ι → B)) ∈ I :=
      I.sum_mem fun i _ ↦ hs i
    have he : (∑ i, (Pi.single i (x i) : ι → B)) = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro i _ hne
        rw [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    exact he ▸ hm

end BMSZ.Orbit.Eigenflag
