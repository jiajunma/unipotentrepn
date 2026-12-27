import CombUnipotent.Theory.GoodUnitaryFairHom

/-! # The top exterior character of the dual nilradical -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

namespace Blocks

variable {pq : Signs} (B : Blocks pq)

theorem triangular_prod (f : B.Index → B.Index → ℂˣ) :
    ∏ a : B.Pairs, f a.val.1 a.val.2 =
      ∏ i, ∏ j, if i < j then f i j else 1 := by
  let p := fun ij : B.Index × B.Index ↦ ij.1 < ij.2
  rw [← Finset.prod_subtype (p := p) (Finset.univ.filter p) (fun _ ↦ by simp)
      (fun ij ↦ f ij.1 ij.2),Finset.prod_filter,Fintype.prod_prod_type]

theorem pair_product (x : B.Levi) :
    (∏ a : B.Pairs, B.pairWeight a.val.1 a.val.2 x) = B.character B.exponent x := by
  have aux (i j : B.Index) :
      (if i < j then B.pairWeight i j x else 1) =
        (B.detAt i x)⁻¹ ^ (if i < j then B.d j else 0) *
        B.detAt j x ^ (if i < j then B.d i else 0) := by
    by_cases h : i < j <;> simp [h,pairWeight]
  rw [B.triangular_prod (fun i j ↦ B.pairWeight i j x)]
  simp only [aux,Finset.prod_mul_distrib]
  conv_lhs =>
    rhs
    rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib,B.character_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,exponent,zpow_sub,
    zpow_natCast,zpow_natCast,mul_comm,inv_pow]
  rfl

theorem top_det (x : B.Levi) :
    (B.dualAction x).det = (B.character B.exponent x : ℂ) := by
  rw [B.dualAction_det,B.pair_product]

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
