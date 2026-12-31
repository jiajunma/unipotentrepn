import CombUnipotent.LeviExtension.CovariantLatticeInjective
import CombUnipotent.LeviExtension.LaurentDegreeRepresentation
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.MatrixChartParameterMap

/-! # The covariant lattice is finite over the Laurent ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi SYD BMSZ.Analysis
open ClassicalSpace ClassicalSpace.PolarOrbit BMSZ.Theory.LeviExtension.CompactBase
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial
open DualPart (momentDescent)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)

/-- The covariant lattice is finite over the Laurent ring. -/
theorem covariant_lattice_finite [Module.Finite (Poly (middle Q E)) N]
    (hcover : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (ρ : H →* End ℂ N) (hs : Mixed.OnSlice hE.adapted.space N) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
      (Module.isTorsionBySet_annihilator _ _).isScalarTower;
    let F := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (ρ h⁻¹));
    ∀ hm : ∀ a : laurentRing hE s N, ∀ x ∈ F, a.val • x ∈ F,
      letI : Module (laurentRing hE s N) ↥F := stableFunctionModule _ F hm;
      Module.Finite (laurentRing hE s N) ↥F := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let D : H → End ℂ (laurentValues (Poly (middle Q E)) N) := fun h ↦
    laurentDegreeAction (Poly (middle Q E)) N (ρ h⁻¹)
  let F := covariantModule hE hl D
  have hi : ∀ h, Function.Injective (D h) := fun h ↦
    covariant_lattice_injective (Q := Q) (E := E) ρ h
  change ∀ hm : ∀ a : laurentRing hE s N, ∀ x ∈ F, a.val • x ∈ F,
    letI : Module (laurentRing hE s N) ↥F := stableFunctionModule _ F hm;
    Module.Finite (laurentRing hE s N) ↥F
  intro hm
  letI : Module (laurentRing hE s N) ↥F := stableFunctionModule _ F hm
  refine laurent_finite hE hcover hc D hi hs hn
    (stableFunctionCarrier _ F hm) ?_ ?_
  · intro y hy
    exact (show y ∈ F from hy).1
  · intro y hy
    exact (show y ∈ F from hy).2

end BMSZ.Theory.LeviExtension.Effective
