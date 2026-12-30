import CombUnipotent.LeviExtension.RegularOmegaProductMem
import CombUnipotent.LeviExtension.RegularOmegaConstantSmul
import CombUnipotent.LeviExtension.RegularOmegaScalar
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # The pointwise product evaluation follows by induction on the regular span -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- The pointwise product evaluation follows by induction on the regular span. -/
theorem regular_omega_product_eval (χ : A →ₐ[ℂ] Ω) {r : G → Ω} {f : G → Z}
    (hr : r ∈ regular A Ω) (hf : f ∈ regular A Z) :
    regularOmegaPoint χ Z (fun g ↦ r g • f g) =
      regularOmegaPoint χ Ω r • regularOmegaPoint χ Z f := by
  have h : ∀ (u : G → Ω), u ∈ regular A Ω →
      regularOmegaPoint χ Z (fun g ↦ u g • f g) =
        regularOmegaPoint χ Ω u • regularOmegaPoint χ Z f := by
    intro u hu
    change u ∈ Submodule.span A
      (Set.range (Function.const G : Ω → G → Ω)) at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨c, rfl⟩
      have hc : regularOmegaPoint χ Ω (Function.const G c) = c := by
        change regularOmegaPoint χ Ω (fun _ : G ↦ c) = c
        exact regular_omega_const χ c
      calc
        regularOmegaPoint χ Z
            (fun g ↦ (Function.const G c) g • f g) =
            regularOmegaPoint χ Z (fun g ↦ c • f g) := by rfl
        _ = c • regularOmegaPoint χ Z f :=
          regular_omega_constant_smul χ c hf
        _ = regularOmegaPoint χ Ω (Function.const G c) •
            regularOmegaPoint χ Z f := by
          rw [hc]
    | zero =>
      have hfun : (fun g ↦ (0 : G → Ω) g • f g) = (0 : G → Z) := by
        funext g
        simp
      rw [hfun]
      simp
    | add x y hx hy ihx ihy =>
      have hfun : (fun g ↦ (x + y) g • f g) =
          (fun g ↦ x g • f g) + (fun g ↦ y g • f g) := by
        funext g
        change (x g + y g) • f g = x g • f g + y g • f g
        exact add_smul _ _ _
      calc
        regularOmegaPoint χ Z (fun g ↦ (x + y) g • f g) =
            regularOmegaPoint χ Z
              ((fun g ↦ x g • f g) + (fun g ↦ y g • f g)) := by
          rw [hfun]
        _ = regularOmegaPoint χ Z (fun g ↦ x g • f g) +
            regularOmegaPoint χ Z (fun g ↦ y g • f g) := by
          rw [map_add]
        _ = regularOmegaPoint χ Ω x • regularOmegaPoint χ Z f +
            regularOmegaPoint χ Ω y • regularOmegaPoint χ Z f := by
          rw [ihx, ihy]
        _ = (regularOmegaPoint χ Ω x + regularOmegaPoint χ Ω y) •
            regularOmegaPoint χ Z f := (add_smul _ _ _).symm
        _ = regularOmegaPoint χ Ω (x + y) • regularOmegaPoint χ Z f := by
          rw [map_add]
    | smul a x hx ih =>
      have hxr : x ∈ regular A Ω := hx
      have hy : (fun g ↦ x g • f g) ∈ regular A Z :=
        regular_omega_product_mem hxr hf
      have hfun : (fun g ↦ (a • x) g • f g) =
          a • (fun g ↦ x g • f g) := by
        funext g
        change (a.val g • x g) • f g = a.val g • (x g • f g)
        exact smul_assoc _ _ _
      calc
        regularOmegaPoint χ Z (fun g ↦ (a • x) g • f g) =
            regularOmegaPoint χ Z (a • (fun g ↦ x g • f g)) := by
          rw [hfun]
        _ = χ a • regularOmegaPoint χ Z (fun g ↦ x g • f g) :=
          regular_omega_scalar χ a hy
        _ = χ a • (regularOmegaPoint χ Ω x • regularOmegaPoint χ Z f) := by
          rw [ih]
        _ = (χ a • regularOmegaPoint χ Ω x) •
            regularOmegaPoint χ Z f := (smul_assoc _ _ _).symm
        _ = regularOmegaPoint χ Ω (a • x) • regularOmegaPoint χ Z f := by
          rw [regular_omega_scalar χ a hxr]
  exact h r hr

end BMSZ.Theory.LeviExtension.CompactBase
