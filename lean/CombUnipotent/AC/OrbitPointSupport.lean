import CombUnipotent.AC.OrbitSupportIdeal

/-! # Pointwise vanishing and the support of a finite coordinate module
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)
variable (x : B →ₐ[k] k)

theorem normalized_kill (b : B) (hb : x b ≠ 0) :
    ∃ c : B, x (c * b) = 1 := by
  refine ⟨algebraMap k B (x b)⁻¹, ?_⟩
  rw [map_mul, x.commutes]
  exact inv_mul_cancel₀ hb

theorem vanishes_iff {X : ModuleCat.{0} R} (hf : finiteOver ι X) :
    vanishes (denominators ι x) X ↔ ¬ coordinateIdeal ι X ≤ RingHom.ker x.toRingHom := by
  let := Module.compHom X ι.toRingHom
  have : Module.Finite B X := hf
  let P : PrimeSpectrum B := ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime _⟩
  have a := Module.mem_support_iff_of_finite (p := P) (M := X)
  change _ ↔ ¬ Module.annihilator B X ≤ P.asIdeal
  rw [← a, Module.notMem_support_iff']
  constructor
  · intro h m
    obtain ⟨_,⟨b,hb,rfl⟩,e⟩ := h m
    exact ⟨b, (show x b ≠ 0 by rw [hb]; exact one_ne_zero), e⟩
  · intro h m
    obtain ⟨b,hb,hm⟩ := h m
    obtain ⟨c,hc⟩ := normalized_kill x b hb
    refine ⟨ι (c*b), ⟨_,hc,rfl⟩, ?_⟩
    change ι b • m = 0 at hm
    rw [map_mul, mul_smul, hm, smul_zero]

end BMSZ.AC.Orbit
