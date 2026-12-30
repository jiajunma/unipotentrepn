import CombUnipotent.LeviExtension.CovariantQuotientIdeal
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Injectivity on the quotient for arbitrary injective right operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- This quotient map is injective without any regularity hypothesis
on the right operators, even if the covariants realize only some values. -/
theorem covariant_injective (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (D : H → End ℂ U) (hi : ∀ h, Function.Injective (D h)) :
    let F := covariantModule hE hl D
    let m := identityIdeal (orbitAlgebra s (grading hE))
    let X : Type := ↥F
    letI : AddCommGroup X := F.addCommGroup
    letI : Module ℂ X := F.module'
    let K : Submodule ℂ X := (m • (⊤ : Submodule (orbitAlgebra s (grading hE)) F)).restrictScalars ℂ
    ∃ e : (X ⧸ K) →ₗ[ℂ] U, Function.Injective e ∧
      ∀ x : F, e (K.mkQ x) = x.val 1 := by
  intro F m X K
  let : AddCommGroup X := F.addCommGroup
  let : Module ℂ X := F.module'
  let f : X →ₗ[ℂ] U := covariantEvaluation hE hl D
  let w : K = LinearMap.ker f := (covariant_quotient_ideal hE hs hl hc D hi).symm
  let e := (Submodule.quotEquivOfEq K _ w).trans f.quotKerEquivRange
  exact ⟨(LinearMap.range f).subtype.comp e.toLinearMap,
    (Submodule.subtype_injective _).comp e.injective, fun _ ↦ rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
