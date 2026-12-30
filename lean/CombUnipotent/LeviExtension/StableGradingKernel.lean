import CombUnipotent.LeviExtension.GeometricEvaluation
import CombUnipotent.LeviExtension.FibreKernelLe

/-! # The covariant kernel is controlled by the orbit-entry ranges -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- The covariant kernel is controlled by the orbit-entry ranges. -/
theorem stable_grading_kernel
    (hcover : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U) :
    let F := covariantModule hE hl (fun h ↦ ρ h⁻¹)
    let X : Type := ↥F
    letI : AddCommGroup X := F.addCommGroup
    letI : Module ℂ X := F.module'
    let e := covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)
    let D := fun i : V × V ↦ Algebra.lsmul ℂ ℂ X (orbitPointEntry s (grading hE) i)
    let A := fun i : V × V ↦ (D i).baseChange Ω
    ∀ P : Submodule Ω (Ω ⊗[ℂ] X),
      LinearMap.ker (e.baseChange Ω) ≤ P ↔
        ∀ (i : V × V) (x : Ω ⊗[ℂ] X), A i x ∈ P := by
  let F := covariantModule hE hl (fun h ↦ ρ h⁻¹)
  let X : Type := ↥F
  letI : AddCommGroup X := F.addCommGroup
  letI : Module ℂ X := F.module'
  let e := covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)
  let D := fun i : V × V ↦ Algebra.lsmul ℂ ℂ X (orbitPointEntry s (grading hE) i)
  change ∀ P : Submodule Ω (Ω ⊗[ℂ] X),
    LinearMap.ker (e.baseChange Ω) ≤ P ↔
      ∀ (i : V × V) (x : Ω ⊗[ℂ] X), ((D i).baseChange Ω) x ∈ P
  have hk : LinearMap.ker (e.baseChange Ω) =
      ⨆ i, LinearMap.range ((D i).baseChange Ω) := by
    simpa [F, X, e, D] using (geometric_evaluation hE Ω hcover hl hc ρ hρ).1
  intro P
  exact fibre_kernel_le (M := Ω ⊗[ℂ] X) (I := V × V)
    (e := e.baseChange Ω) (A := fun i : V × V ↦ (D i).baseChange Ω)
    (P := P) (hk := hk)

end BMSZ.Theory.LeviExtension.CompactBase
