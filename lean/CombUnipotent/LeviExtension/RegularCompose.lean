import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Applying a regular operator family to a regular vector family preserves regularity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Applying a regular operator family to a regular vector family preserves regularity. -/
theorem regular_compose (T : G → U →ₗ[ℂ] W)
    (hT : ∀ u, (fun g ↦ T g u) ∈ regular A W)
    {y : G → U} (hy : y ∈ regular A U) :
    (fun g ↦ T g (y g)) ∈ regular A W := by
  change y ∈ Submodule.span A (Set.range (Function.const G : U → G → U)) at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨u, rfl⟩
      simpa [Function.const] using hT u
  | zero =>
      have h0 : (0 : G → W) ∈ regular A W := Submodule.zero_mem _
      convert h0 using 1
      funext g
      simp
  | add x y hx hy ihx ihy =>
      have hadd := (regular A W).add_mem ihx ihy
      convert hadd using 1
      funext g
      simp
  | smul a x hx ihx =>
      have hsmul := (regular A W).smul_mem a ihx
      convert hsmul using 1
      funext g
      change T g (a.val g • x g) = a.val g • T g (x g)
      exact map_smul (T g) _ _

end BMSZ.Theory.LeviExtension.CompactBase
