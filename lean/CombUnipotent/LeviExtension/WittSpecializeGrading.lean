import CombUnipotent.LeviExtension.WittRelationRange
import CombUnipotent.LeviExtension.WittGradingSplit
import CombUnipotent.LeviExtension.PairedWittNilpotent

/-! # Every grading difference at a split point follows from the total relations -/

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

/-- Every grading difference at a split point follows from the total relations. -/
theorem witt_specialize_grading (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {c d : S} {c₀ d₀ : Ω} (hc : d*c = 1) (hc₀ : d₀*c₀ = 1)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E)) (hy : IsNilpotent y)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target (wittSymbol hE s φ c) c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target (wittSymbol hE s φ c) c d) M]
    (l : Coordinate V) (m : M) :
    gradingCoefficient hE s hs hn φ hφ hc l • m - read l ((1 : Ω) ⊗ₜ[ℂ] grading hE) • m ∈
      (totalFibreRelations (wittSymbol hE s φ c) c d
        (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) c₀ M) := by
  obtain ⟨hq, hl₀, hr₀⟩ := witt_grading_split hE y
  exact witt_relation_range hE s hs hn φ hφ hc hc₀ hq hl₀ hr₀
    (paired_witt_nilpotent hE hy) M l m

end BMSZ.Theory.LeviExtension.Effective
