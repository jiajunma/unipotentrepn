import CombUnipotent.AC.LocalAction

/-! # JAMS Definition 8.1 with the actual tensor condition -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

variable {A : Type} [CommRing A] [Algebra ℂ A] [Module A M] [IsScalarTower ℂ A M]
  (C : Subalgebra ℂ (G → ℂ)) (ρ : G →* (A →ₐ[ℂ] A)) (k : G →* Module.End ℂ M)

/-- The coordinate algebra is given as regular functions on the complex
points of a linear algebraic group. Test each vector using all scalar
coefficients and require a finite-dimensional space containing its orbit. -/
def Regular {X : Type} [AddCommGroup X] [Module ℂ X] (v : G → Module.End ℂ X) : Prop :=
  ∀ x : X, (∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ ∀ g, v g x ∈ U) ∧
    ∀ l : Dual ℂ X, (fun g ↦ l (v g x)) ∈ C

def multiply (A M : Type) [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
    [Module A M] [IsScalarTower ℂ A M] : (A ⊗[ℂ] M) →ₗ[ℂ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun (a : A) (x : M) ↦ a • x)
    (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ smul_assoc _ _ _)
    (fun _ _ _ ↦ smul_add _ _ _) (by
      intro c a x
      rw [← IsScalarTower.algebraMap_smul A c x,← IsScalarTower.algebraMap_smul A c (a • x)]
      exact smul_comm _ _ _))

/-- The monoid homomorphism into algebra endomorphisms gives
automorphisms since the acting group has inverses. -/
def Equivariant : Prop :=
  Regular C (fun g ↦ (ρ g).toLinearMap) ∧ Regular C k ∧
    ∀ g z, multiply A M (TensorProduct.map (ρ g).toLinearMap (k g) z) =
      k g (multiply A M z)

theorem tensor_iff :
    Equivariant C ρ k ↔
      Regular C (fun g ↦ (ρ g).toLinearMap) ∧ Regular C k ∧
        ∀ g (a : A) x, k g (a • x) = ρ g a • k g x := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h g a x
    exact (h g (a ⊗ₜ[ℂ] x)).symm
  · intro h g z
    induction z using TensorProduct.inductionOn with
    | tmul a x => exact (h g a x).symm
    | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

end BMSZ.AC.Affine
