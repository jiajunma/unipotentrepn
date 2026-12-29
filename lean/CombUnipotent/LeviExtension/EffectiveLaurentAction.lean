import CombUnipotent.LeviExtension.EffectivePunctured

/-! # The action of the punctured symbol on pure tensors of the actual source -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

attribute [local instance] coeffModule

variable {P U : Type} [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module P U]

theorem extension_smul (p : P) (u : punctured P U) (x : U) :
    extension P U p • (u ⊗ₜ[coeff P U] x) = u ⊗ₜ[coeff P U] (p • x) := by
  change algebraMap (coeff P U) (punctured P U) (projection P U p) • _ = _
  rw [IsScalarTower.algebraMap_smul,TensorProduct.smul_tmul',TensorProduct.smul_tmul,
    projection_smul]

variable {G V N : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
  [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
  [IsScalarTower ℂ (Poly (middle Q E)) N]

omit [Module ℂ N] [IsScalarTower ℂ (Poly (middle Q E)) N] in
theorem laurent_action (hx : Mixed.OnSlice hE.adapted.space N)
    (l : Coordinate V) (k : G) (u : punctured (Poly (middle Q E)) N) (x : N) :
    read l (laurentSymbol hE s N k) • (u ⊗ₜ[coeff (Poly (middle Q E)) N] x) =
      l ((s.rep k).conj (grading hE)) •
        ((T 1 * u) ⊗ₜ[coeff (Poly (middle Q E)) N] x) +
      u ⊗ₜ[coeff (Poly (middle Q E)) N]
        ((MvPolynomial.X ((l.comp (s.rep k).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) • x) := by
  rw [laurentSymbol,witt_entry hE s _ (fun p h ↦ extension_zero _ _ p (hx p fun y _ ↦ h y)),
    add_smul,extension_smul,mul_comm,mul_smul,IsScalarTower.algebraMap_smul]
  rfl

end BMSZ.Theory.LeviExtension.Effective
