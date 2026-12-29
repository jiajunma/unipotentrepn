import CombUnipotent.AC.OrbitPointAction

/-! # Finite images and simultaneous denominators
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

theorem finite_image {X Y : ModuleCat.{0} R} (f : X →ₗ[R] Y) (hf : Function.Surjective f) (hx : finiteOver ι X) :
  finiteOver ι Y := by
  let _ : Module B X := Module.compHom X ι.toRingHom
  let _ : Module B Y := Module.compHom Y ι.toRingHom
  have : Module.Finite B X := hx
  let g : X →ₗ[B] Y :=
    { toFun := f
      map_add' := f.map_add'
      map_smul' := fun b => map_smul f (ι b) }
  exact Module.Finite.of_surjective (f := g) hf

theorem denominator_product (x : B →ₐ[k] k) {X Y : ModuleCat.{0} R} (hx : vanishes (denominators ι x) X) (hy : vanishes (denominators ι x) Y) :
  vanishes (denominators ι x) (ModuleCat.of R (X × Y)) := by
  rintro ⟨v, w⟩
  obtain ⟨r, hr, hrv⟩ := hx v
  obtain ⟨s, hs, hsw⟩ := hy w
  obtain ⟨b, hb, rfl⟩ := hr
  obtain ⟨c, hc, rfl⟩ := hs
  have hb' : x b = 1 := hb
  have hc' : x c = 1 := hc
  refine ⟨ι (b * c), ?_, ?_⟩
  · refine ⟨b * c, ?_, rfl⟩
    change x (b * c) = 1
    rw [map_mul, hb', hc', mul_one]
  · apply Prod.ext
    · change (ι (b * c)) • v = 0
      rw [mul_comm b c, map_mul, mul_smul, hrv, smul_zero]
    · change (ι (b * c)) • w = 0
      rw [map_mul, mul_smul, hsw, smul_zero]

end BMSZ.AC.Orbit
