import CombUnipotent.Homogeneous.CharacterValue

/-! # Recovering a vector from its linear coordinates -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {A : CoordAlg K X} {χ : A →ₐ[K] K}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {v u : X → V} {a b : V}

/-- Simultaneous evaluation of all linear coordinates. -/
def VectorValue (χ : A →ₐ[K] K) (v : X → V) (a : V) : Prop :=
  ∀ l : Module.Dual K V, HasValue χ (fun x ↦ l (v x)) (l a)

namespace VectorValue

theorem polynomial (h : VectorValue χ v a) : PolynomialVector A v := fun l ↦ (h l).mem

theorem constant (χ : A →ₐ[K] K) (a : V) : VectorValue χ (fun _ ↦ a) a :=
  fun l ↦ HasValue.constant χ (l a)

theorem linear (h : VectorValue χ v a) (L : V →ₗ[K] W) :
    VectorValue χ (fun x ↦ L (v x)) (L a) := fun l ↦ h (l.comp L)

theorem of_eq [FiniteDimensional K V] (h : VectorValue χ v a)
    (k : VectorValue χ u b) (he : ∀ t, v t = u t) : a = b := by
  let e := (Module.finBasis K V).equivFun
  apply e.injective
  funext j
  let l := (LinearMap.proj j).comp e.toLinearMap
  exact (h l).of_eq (k l) (fun t ↦ congrArg l (he t))

theorem of_coordinates {ι : Type*} [Fintype ι] (e : Module.Basis ι K V)
    (h : ∀ j, HasValue χ (fun t ↦ e.equivFun (v t) j) (e.equivFun a j)) :
    VectorValue χ v a := by
  intro l
  have he (z : V) : l z = ∑ j, e.equivFun z j * l (e j) := by
    have hw := congrArg l (e.equivFun.symm_apply_apply z)
    rw [Module.Basis.equivFun_symm_apply,map_sum] at hw
    simp only [map_smul,smul_eq_mul] at hw
    exact hw.symm
  rw [he a,show (fun x ↦ l (v x)) = (fun x ↦ ∑ j, e.equivFun (v x) j * l (e j)) from
    funext fun x ↦ he (v x)]
  exact HasValue.sum _ _ _ fun j ↦ (h j).mul (HasValue.constant _ _)

end VectorValue

theorem PolynomialVector.at_character [FiniteDimensional K V] (h : PolynomialVector A v)
    (χ : A →ₐ[K] K) : ∃ a, VectorValue χ v a := by
  let e := Module.finBasis K V
  let p := fun j ↦ (⟨_,h ((LinearMap.proj j).comp e.equivFun.toLinearMap)⟩ : A)
  refine ⟨e.equivFun.symm (fun j ↦ χ (p j)), VectorValue.of_coordinates e ?_⟩
  intro j
  rw [e.equivFun.apply_symm_apply]
  exact ⟨(p j).property,rfl⟩

end BMSZ.Homogeneous
