import CombUnipotent.LeviExtension.GradingCoefficient
import CombUnipotent.LeviExtension.WittGradingRelations
import CombUnipotent.LeviExtension.WittPairedEntry

/-! # Every grading difference maps the full module into the original relations -/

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

/-- Every grading difference maps the full module into the original relations. -/
theorem witt_relation_range (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {c d : S} {c₀ d₀ : Ω} (hc : d*c = 1) (hc₀ : d₀*c₀ = 1)
    {q₀ v₀ : Ω ⊗[ℂ] End ℂ V}
    (hq : q₀ ^ 3 = q₀) (hl₀ : q₀ * v₀ = 0) (hr₀ : v₀ * q₀ = 0)
    (hv : IsNilpotent v₀)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target (wittSymbol hE s φ c) c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target (wittSymbol hE s φ c) c d) M]
    (l : Coordinate V) (m : M) :
    gradingCoefficient hE s hs hn φ hφ hc l • m - read l q₀ • m ∈
      (totalFibreRelations (wittSymbol hE s φ c) c d (c₀ • q₀ + v₀) c₀ M) := by
  exact witt_paired_entry
    (witt_grading_relations hE s hs hn φ hφ hc hc₀ hq hl₀ hr₀ hv M)
    l (gradingCoefficient hE s hs hn φ hφ hc l) rfl m

end BMSZ.Theory.LeviExtension.Effective
