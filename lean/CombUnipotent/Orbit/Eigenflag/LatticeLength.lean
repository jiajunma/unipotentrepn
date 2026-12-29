import CombUnipotent.Orbit.Eigenflag.CokernelPower

/-! # Length invariance for two lattices under a uniform scalar bound -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open BMSZ.AC.Orbit

variable {R L M N : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Submonoid R)

/-- Clearing denominators for a lattice inclusion gives a map
in the opposite direction. Both composites are equal to the specified
power of the parameter acting on the corresponding module. -/
theorem lattice_reverse (f : M →ₗ[R] N) (hf : Function.Injective f) {s : R} {n : ℕ}
    (hb : ∀ y, ∃ x, f x = s ^ n • y) :
    ∃ g : N →ₗ[R] M,
      g.comp f = algebraMap R (Module.End R M) s ^ (n + 1) ∧
      f.comp g = algebraMap R (Module.End R N) s ^ (n + 1) := by
  have hd (y : N) : ∃ x, f x = s ^ (n + 1) • y := by
    obtain ⟨x,hx⟩ := hb (s • y)
    exact ⟨x,by rw [hx,pow_succ,mul_smul]⟩
  choose t ht using hd
  let g : N →ₗ[R] M :=
    { toFun := t
      map_add' := fun x y ↦ hf (by rw [map_add,ht,ht,ht,smul_add])
      map_smul' := fun a x ↦ hf (by rw [map_smul,ht,ht]; exact smul_comm _ _ _) }
  refine ⟨g,?_,?_⟩
  · rw [← map_pow]
    apply LinearMap.ext
    intro x
    apply hf
    change f (t (f x)) = f (s ^ (n + 1) • x)
    rw [map_smul,ht]
  · rw [← map_pow]
    exact LinearMap.ext ht

theorem scalar_iterate_injective {s : R} (hs : Function.Injective (fun y : M ↦ s • y))
    (n : ℕ) : Function.Injective (algebraMap R (Module.End R M) s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Function.injective_id
  | succ n ih => rw [pow_succ']; exact hs.comp ih

/-- Localized lengths modulo the parameter are unchanged by any
lattice inclusion with quotient killed by a fixed parameter power. -/
theorem lattice_length (f : M →ₗ[R] N) (hf : Function.Injective f) {s : R} {n : ℕ}
    (hs : Function.Injective (fun y : N ↦ s • y)) (hb : ∀ y, ∃ x, f x = s ^ n • y) :
    cokernel_length S (algebraMap R (Module.End R M) s) =
      cokernel_length S (algebraMap R (Module.End R N) s) := by
  obtain ⟨g,hg,hg'⟩ := lattice_reverse f hf hb
  have ht : Function.Injective (f.comp g) := hg'.symm ▸ scalar_iterate_injective hs (n + 1)
  refine cokernel_length_exchange S f g _ _ n hf (fun _ _ h ↦ ht (congrArg f h)) ?_ hs hg hg'
  intro a b h
  apply hf
  apply hs
  change (s • f a) = (s • f b)
  rw [← map_smul,← map_smul]
  exact congrArg f h

end BMSZ.Orbit.Eigenflag
