import CombUnipotent.Theory.FinePhaseBlocks

/-! # Checking compact characters on the kernel and one reflection per block -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}
variable {H : Type} [Group H] {p : H →* Factors b} {χ ψ : H →* ℂ}

/-- Only one chosen lift of one reflection is used in each block.
The empty list of blocks contributes no reflection tests. -/
structure Tests (p : H →* Factors b) (χ ψ : H →* ℂ) : Prop where
  kernel : ∀ h, p h = 1 → χ h = ψ h
  reflection : ∀ i : Fin b.length, ∃ (v : Euclid (Piece b i)) (_ : ‖v‖ = 1) (h : H),
    p h = single i (ℝ ∙ v)ᗮ.reflection ∧ χ h = ψ h

namespace Tests
variable (t : Tests p χ ψ)
    (lift : ∀ i, ∀ f : Rot (Piece b i), ∃ h, p h = single i f)
include lift

private theorem invariant (i : Fin b.length) :
    ∀ x ∈ ((χ.eqLocus ψ).map p).comap (single i), ∀ g,
      g*x*g⁻¹ ∈ ((χ.eqLocus ψ).map p).comap (single i) := by
  intro x hx g
  obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hx)
  obtain ⟨u,hu⟩ := lift i g
  have H (r : H →* ℂ) : r (u*y*u⁻¹) = r y := by
    rw [map_mul,map_mul,mul_comm (r u),mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  refine Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨u*y*u⁻¹,?_,?_⟩)
  · exact (H χ).trans (Eq.trans hy (H ψ).symm)
  · rw [map_mul,map_mul,map_inv,hu,he,map_mul,map_mul,map_inv]

include t

theorem all (i : Fin b.length) (f : Rot (Piece b i)) : single i f ∈ (χ.eqLocus ψ).map p := by
  obtain ⟨v,hv,h,he,hh⟩ := t.reflection i
  let N := ((χ.eqLocus ψ).map p).comap (single i)
  have hN : N = ⊤ :=
    generate N (invariant lift i) v hv
      (Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨h,hh,he⟩))
  exact Subgroup.mem_comap.mp (show f ∈ N by rw [hN]; trivial)

theorem equal (orthogonal : ∀ h, ∀ j, (p h j).valᵀ = (p h j).inv) : χ = ψ := by
  ext h
  obtain ⟨u,hu,he⟩ := Subgroup.mem_map.mp (product _ (t.all lift) _ (orthogonal h))
  have hx : h * u⁻¹ ∈ χ.eqLocus ψ := t.kernel _ (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have hh := (χ.eqLocus ψ).mul_mem hx hu
  rw [inv_mul_cancel_right] at hh
  exact hh

end Tests

end BMSZ.Theory.FinePhase
