import CombUnipotent.LeviExtension.WittFibrePoint
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionTower
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.SectionGradingLaurent

/-! # Construct the conjugation data from proper fibre relations -/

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
    {c₀ : Ω} {x : Ω ⊗[ℂ] End ℂ V}
attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct the conjugation data from proper fibre relations. -/
theorem punctured_witt_point [IsAlgClosed Ω]
    (hcover : ClassicalCover s)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (hc₀ : c₀ ≠ 0)
    (F : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (hm : ∀ b : laurentRing hE s N, ∀ f ∈ F, b.val • f ∈ F)
    (hP : sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) F hm x c₀ ≠ ⊤) :
    ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (y : Ω ⊗[ℂ] End ℂ (middle Q E)),
      IsNilpotent y ∧
        geometricConjugation s χ
          (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) = x := by
  letI : Module (laurentRing hE s N) ↥F := stableFunctionModule _ F hm
  letI : IsScalarTower ℂ (laurentRing hE s N) ↥F := stable_function_tower _ F hm
  letI : Module (laurentRing hE s N) (Ω ⊗[ℂ] ↥F) :=
    actionExtensionModule Ω (laurentRing hE s N) ↥F
  letI := action_extension_tower Ω (laurentRing hE s N) ↥F
  exact witt_fibre_point hE s hcover hs hn hc₀ (Ω ⊗[ℂ] ↥F) hP

end BMSZ.Theory.LeviExtension.Effective
