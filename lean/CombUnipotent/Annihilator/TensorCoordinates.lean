import CombUnipotent.Annihilator.Blocks

/-! # Evaluating a tensor against arbitrary linear forms -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

namespace TensorCoordinates
variable {F E : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E]
    {I J : Type} [Fintype I] [Fintype J] (b : Basis I ℂ F) (e : Basis J ℂ F)

/-- Evaluate in the first factor and leave the second one alone. -/
def collect (x : I → E) (ℓ : Dual ℂ F) : E := ∑ i, ℓ (b i) • x i

theorem collect_coord (x : I → E) (i : I) :
    collect b x (b.coord i) = x i := by
  simp [collect,Basis.coord_apply]

theorem resolve (v : F) (ℓ : Dual ℂ F) :
    ∑ j, ℓ (e j) * e.coord j v = ℓ v := by
  have hv := congrArg ℓ (e.sum_repr v)
  rw [map_sum] at hv
  exact (Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul,smul_eq_mul,mul_comm]; rfl).trans hv

theorem contraction (x : I → E) (a : Module.End ℂ F) (ℓ : Dual ℂ F) :
    collect e (fun j ↦ collect b x ((e.coord j).comp a)) ℓ =
      collect b x (ℓ.comp a) := by
  simp only [collect,LinearMap.comp_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,resolve e]

theorem expand (x : I → E) (ℓ : Dual ℂ F) :
    collect e (fun j ↦ collect b x (e.coord j)) ℓ = collect b x ℓ :=
  contraction b e x 1 ℓ

/-- Change the basis of the first factor. The two finite index
types need not be definitionally equal. -/
def changeBasis : (I → E) ≃ₗ[ℂ] (J → E) where
  toFun x j := collect b x (e.coord j)
  invFun y i := collect e y (b.coord i)
  left_inv x := funext fun i ↦ (expand b e x (b.coord i)).trans (collect_coord b x i)
  right_inv y := funext fun j ↦ (expand e b y (e.coord j)).trans (collect_coord e y j)
  map_add' x y := by funext j; simp [collect,smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [collect,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

theorem transport (x : I → E) (a : Module.End ℂ F) (d : Module.End ℂ E) (ℓ : Dual ℂ F) :
    collect b (fun j ↦ d (x j) + collect b x ((b.coord j).comp a)) ℓ =
      d (collect b x ℓ) + collect b x (ℓ.comp a) := by
  rw [← contraction b b x a ℓ]
  simp only [collect,smul_add,Finset.sum_add_distrib,map_sum,map_smul]

end TensorCoordinates
end BMSZ.Counting.Continuation.AV
