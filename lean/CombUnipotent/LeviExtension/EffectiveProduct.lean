import CombUnipotent.LeviExtension.EffectiveEntry
import Mathlib.RingTheory.Ideal.Operations

/-! # Products of matrix coordinates in successive ideal powers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {S X : Type} [CommRing S] [Algebra ℂ S] [Ring X] [Algebra ℂ X]

theorem read_left (l : Dual ℂ X) (c : S) (x : X) (u : S ⊗[ℂ] X) :
    read l (c ⊗ₜ[ℂ] x * u) = c * read (l.comp (LinearMap.mul ℂ X x)) u := by
  induction u with
  | tmul a y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,read_pure,read_pure,mul_smul_comm]
    rfl
  | add _ _ hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]

theorem read_product {ι : Type} [Fintype ι] (b : Basis ι ℂ X) (l : Dual ℂ X)
    (u v : S ⊗[ℂ] X) :
    read l (u * v) = ∑ i, read (b.coord i) u * read (l.comp (LinearMap.mul ℂ X (b i))) v := by
  conv_lhs => rw [expand b u,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ read_left _ _ _ _

theorem power_entries [FiniteDimensional ℂ X] (I : Ideal S) (u : S ⊗[ℂ] X)
    (h : ∀ l : Dual ℂ X, read l u ∈ I) (d : ℕ) (l : Dual ℂ X) :
    read l (u ^ d) ∈ I ^ d := by
  induction d generalizing l with
  | zero => rw [pow_zero I,Ideal.one_eq_top]; trivial
  | succ d ih =>
    rw [pow_succ' u,pow_succ' I,read_product (Module.finBasis ℂ X)]
    exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (h _) (ih _)

end BMSZ.Theory.LeviExtension.Effective
