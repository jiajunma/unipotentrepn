import CombUnipotent.LeviExtension.PairedSymbolPower
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Recover the grading over the effective Witt ring and at the geometric point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]

/-- Recover the grading over the effective Witt ring and at the geometric point. -/
theorem paired_witt_power (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} (hc : d*c = 1) (hc₀ : d₀*c₀ = 1)
    (hd : ((fun _ : G ↦ d), d₀) ∈ B) {q₀ v₀ : Ω ⊗[ℂ] End ℂ V}
    (hq : q₀ ^ 3 = q₀) (hl₀ : q₀ * v₀ = 0) (hr₀ : v₀ * q₀ = 0)
    (hv : IsNilpotent v₀)
    (hX : pairedCoordinates B (wittSymbol hE s φ c) (c₀ • q₀ + v₀)) :
    pairedCoordinates B (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) q₀ := by
  obtain ⟨n, _, hp⟩ := uniform_power (S := S) hs hn
  exact paired_symbol_power (u := matrixAt φ)
    (middleLift hE) (grading hE) (fun g ↦ (s.rep g).conjAlgEquiv ℂ)
    (middle_mul hE) (grading_cubic hE) (grading_mul_middle hE)
    (middle_mul_grading hE) hc hc₀ hd ⟨n, hp φ hφ⟩
    hq hl₀ hr₀ hv hX

end BMSZ.Theory.LeviExtension.Effective
