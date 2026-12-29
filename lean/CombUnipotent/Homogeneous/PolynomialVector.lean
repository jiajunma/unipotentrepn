import CombUnipotent.Homogeneous.PolynomialAction

/-! # Polynomial vectors and evaluation of a varying linear map -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : CoordAlg K X} {v : X → V} {ι : Type*}

/-- A vector-valued polynomial map, tested by all linear coordinates. -/
def PolynomialVector (A : CoordAlg K X) (v : X → V) : Prop :=
  ∀ l : Module.Dual K V, (fun x ↦ l (v x)) ∈ A

namespace PolynomialVector

theorem linear (h : PolynomialVector A v) (e : V →ₗ[K] W) :
    PolynomialVector A (fun x ↦ e (v x)) := fun m ↦ h (m.comp e)

theorem pull {D : CoordAlg K Y} {f : Y → X} (h : PolynomialVector A v) (hf : RegularPull D A f) :
    PolynomialVector D (fun y ↦ v (f y)) := fun m ↦ hf (h m)

theorem scale {a : X → K} (h : PolynomialVector A v) (ha : a ∈ A) :
    PolynomialVector A (fun x ↦ a x • v x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact A.mul_mem ha (h l)

theorem coordinate [Fintype ι] (e : Module.Basis ι K V)
    (h : ∀ j, (fun x ↦ e.equivFun (v x) j) ∈ A) : PolynomialVector A v := by
  intro l
  have he : (fun x ↦ l (v x)) = ∑ j, (fun x ↦ e.equivFun (v x) j * l (e j)) := by
    funext x
    have he := congrArg l (e.equivFun.symm_apply_apply (v x))
    rw [Module.Basis.equivFun_symm_apply,map_sum] at he
    simp only [Finset.sum_apply,map_smul,smul_eq_mul] at he ⊢
    exact he.symm
  rw [he]
  exact A.sum_mem (fun j _ ↦ A.mul_mem (h j) (constant_mem A _))

/-- Evaluate a polynomial family of linear maps on a polynomial section. -/
theorem apply [FiniteDimensional K V] {T : X → V →ₗ[K] W}
    (hT : ∀ w, PolynomialVector A (fun x ↦ T x w)) (h : PolynomialVector A v) :
    PolynomialVector A (fun x ↦ T x (v x)) := by
  let e := Module.finBasis K V
  intro l
  have he : (fun x ↦ l (T x (v x))) =
      ∑ j, (fun x ↦ e.equivFun (v x) j * l (T x (e j))) := by
    funext x
    have hw := congrArg (l.comp (T x)) (e.equivFun.symm_apply_apply (v x))
    rw [Module.Basis.equivFun_symm_apply,map_sum] at hw
    simp only [LinearMap.comp_apply,Finset.sum_apply,map_smul,smul_eq_mul] at hw ⊢
    exact hw.symm
  rw [he]
  exact A.sum_mem (fun j _ ↦ A.mul_mem (h ((LinearMap.proj j).comp e.equivFun.toLinearMap))
    (hT (e j) l))

end PolynomialVector

end BMSZ.Homogeneous
