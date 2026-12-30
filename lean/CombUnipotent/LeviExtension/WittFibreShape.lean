import CombUnipotent.LeviExtension.PairedWittShape
import CombUnipotent.LeviExtension.PairedWittExtraction
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Extract the Witt grading pair and apply the shape theorem -/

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
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {x : Ω ⊗[ℂ] End ℂ V}

/-- Extract the Witt grading pair and apply the shape theorem. -/
theorem witt_fibre_shape [IsAlgClosed Ω] (hcover : ClassicalCover s)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    (hc : d * c = 1)
    (hp : ((fun _ : G ↦ c), c₀) ∈ B)
    (hd : ((fun _ : G ↦ d), d₀) ∈ B)
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (hX : pairedCoordinates B (wittSymbol hE s φ c) x) :
    ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (y : Ω ⊗[ℂ] End ℂ (middle Q E)),
      IsNilpotent y ∧
        geometricConjugation s χ
          (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) = x := by
  obtain ⟨q₀, hq, hleft, hright, hnil⟩ :=
    paired_witt_extraction hE s hs hn φ hφ hc hp hd h0 hX
  exact paired_witt_shape hE s hcover h0 q₀ hq hleft hright hnil

end BMSZ.Theory.LeviExtension.Effective
