import CombUnipotent.LeviExtension.EffectiveWitt
import CombUnipotent.LeviExtension.EffectiveTarget

/-! # The recovered grading entry in the algebra of the total matrix -/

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

/-- A grading coordinate as an element of the total target algebra,
constructed over the effective coefficient algebra before taking fibres. -/
def gradingCoefficient (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {c d : S} (hc : d*c = 1) (l : Coordinate V) :
    target (wittSymbol hE s φ c) c d :=
  ⟨_, witt_recovery hE s hs hn φ hφ hc (second_mem _ c d) (inside_target _ c d) l⟩

end BMSZ.Theory.LeviExtension.Effective
