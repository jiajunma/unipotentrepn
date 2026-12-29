import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Linear coordinates on matrices over a complex coefficient algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {S X Y : Type} [CommRing S] [Algebra ℂ S]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Evaluate a complex linear form on the matrix factor. -/
def read (l : Dual ℂ X) : S ⊗[ℂ] X →ₗ[ℂ] S :=
  (TensorProduct.rid ℂ S).toLinearMap.comp (l.lTensor S)

theorem read_pure (l : Dual ℂ X) (c : S) (x : X) :
    read l (c ⊗ₜ[ℂ] x) = l x • c := rfl

theorem read_smul (l : Dual ℂ X) (c : S) (u : S ⊗[ℂ] X) :
    read l (c • u) = c * read l u := by
  induction u with
  | tmul a x =>
    rw [TensorProduct.smul_tmul',read_pure,read_pure,mul_smul_comm,smul_eq_mul]
  | add _ _ hx hy => rw [smul_add,map_add,hx,hy,map_add,mul_add]

theorem read_map (f : X →ₗ[ℂ] Y) (l : Dual ℂ Y) (u : S ⊗[ℂ] X) :
    read l (f.lTensor S u) = read (l.comp f) u := by
  induction u with
  | tmul => rfl
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add]

theorem expand {ι : Type} [Fintype ι] (b : Basis ι ℂ X) (u : S ⊗[ℂ] X) :
    u = ∑ i, read (b.coord i) u ⊗ₜ[ℂ] b i := by
  induction u with
  | tmul a x =>
    conv_lhs => rw [← b.sum_repr x,TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [read_pure,Basis.coord_apply,TensorProduct.smul_tmul]
  | add x y hx hy =>
    simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy

theorem read_ext [FiniteDimensional ℂ X] {u v : S ⊗[ℂ] X}
    (h : ∀ l : Dual ℂ X, read l u = read l v) : u = v := by
  let b := Module.finBasis ℂ X
  rw [expand b u,expand b v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h]

end BMSZ.Theory.LeviExtension.Effective
