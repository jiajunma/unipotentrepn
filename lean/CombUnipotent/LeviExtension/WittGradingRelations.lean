import CombUnipotent.LeviExtension.PairedWittPower
import CombUnipotent.LeviExtension.RelationTargetPair
import CombUnipotent.LeviExtension.WittInverseParameter

/-! # All grading coordinates agree modulo the parameter and total entry relations -/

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

/-- All grading coordinates agree modulo the parameter and total entry relations. -/
theorem witt_grading_relations (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {c d : S} {c₀ d₀ : Ω} (hc : d*c = 1) (hc₀ : d₀*c₀ = 1)
    {q₀ v₀ : Ω ⊗[ℂ] End ℂ V}
    (hq : q₀ ^ 3 = q₀) (hl₀ : q₀ * v₀ = 0) (hr₀ : v₀ * q₀ = 0)
    (hv : IsNilpotent v₀)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target (wittSymbol hE s φ c) c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target (wittSymbol hE s φ c) c d) M] :
    pairedCoordinates (relationPairRing (target (wittSymbol hE s φ c) c d)
      (totalFibreRelations (wittSymbol hE s φ c) c d (c₀ • q₀ + v₀) c₀ M))
      (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) q₀ := by
  have hd := witt_inverse_parameter (wittSymbol hE s φ c) c d
    (c₀ • q₀ + v₀) c₀ M d₀ hc hc₀
  have hX := relation_target_pair (wittSymbol hE s φ c) c d
    (c₀ • q₀ + v₀) c₀ M
  exact paired_witt_power hE s hs hn φ hφ hc hc₀ hd hq hl₀ hr₀ hv hX

end BMSZ.Theory.LeviExtension.Effective
