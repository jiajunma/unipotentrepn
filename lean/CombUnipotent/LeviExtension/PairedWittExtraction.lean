import CombUnipotent.LeviExtension.PairedSymbolShape
import CombUnipotent.LeviExtension.PairedWittPower
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Apply uniform matrix power to the generic paired-symbol shape lemma -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

/-- Apply uniform matrix power to the generic paired-symbol shape lemma. -/
theorem paired_witt_extraction {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {B : Subalgebra ℂ ((G → S) × Ω)} {c d : S} {c₀ d₀ : Ω}
    {x : Ω ⊗[ℂ] End ℂ V}
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    (hc : d * c = 1)
    (hp : ((fun _ : G ↦ c), c₀) ∈ B)
    (hd : ((fun _ : G ↦ d), d₀) ∈ B)
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (hX : pairedCoordinates B (wittSymbol hE s φ c) x) :
    ∃ q₀ : Ω ⊗[ℂ] End ℂ V,
      pairedCoordinates B (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) q₀ ∧
        q₀ * (x - c₀ • q₀) = 0 ∧
        (x - c₀ • q₀) * q₀ = 0 ∧
        IsNilpotent (x - c₀ • q₀) := by
  obtain ⟨n, _, hv⟩ := uniform_power (S := S) hs hn
  obtain ⟨q₀, hq₀, h₁, h₂, h₃⟩ :=
    paired_symbol_shape (n := n) (j := middleLift hE) (a := grading hE)
      (e := fun g : G ↦ (s.rep g).conjAlgEquiv ℂ) (c := c)
      (u := matrixAt φ) (middle_mul hE) (grading_cubic hE)
      (grading_mul_middle hE) (middle_mul_grading hE) hc (hv φ hφ) hp hd h0 hX
  exact ⟨q₀, hq₀, h₁, h₂, h₃⟩

end BMSZ.Theory.LeviExtension.Effective
