import CombUnipotent.Analysis.CartanLieGrading

/-! # Two triangular blocks when the grading has square minus one -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Module Finset Regular

def triMap (C : ClassicalSpace V) (d : Bool) {n : ℕ} (u : Fin n → V) :
    C.p →ₗ[ℂ] (Triangle n d → ℂ) :=
  LinearMap.pi fun i ↦ coeff C (u i.1) (u i.2.val)

theorem tri_zero (hC : Matched C R) {n : ℕ} {u : Fin n → V} {A : C.p}
    (h : triMap C (diagonal R) u A = 0) (i j) : coeff C (u i) (u j) A = 0 := by
  have he (k l : Fin n) (hlt : l < k) : coeff C (u k) (u l) A = 0 := by
    have hh : l ∈ (if diagonal R then Iic k else Iio k) := by
      split
      · exact mem_Iic.mpr hlt.le
      · exact mem_Iio.mpr hlt
    exact congrFun h ⟨k,l,hh⟩
  rcases lt_trichotomy j i with hlt|rfl|hlt
  · exact he _ _ hlt
  · by_cases d : diagonal R = true
    · exact congrFun h ⟨j,j,by simp [d]⟩
    · have he := coeff_symm A (u j) (u j)
      simp [hC.eps,sign,d] at he
      exact neg_eq_self.mp he.symm
  · exact coeff_swap_zero A (he _ _ hlt)

theorem opposite_dim [FiniteDimensional ℂ V] (hC : Matched C R) (hd : C.d = -1) :
    finrank ℂ C.p ≤ Fintype.card (Triangle R.p (diagonal R)) +
      Fintype.card (Triangle R.q (diagonal R)) := by
  let f := (triMap C (diagonal R) (pos C)).prod (triMap C (diagonal R) (neg C))
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro A h
    refine coeff_inj A (tri_zero hC (congrArg Prod.fst h)) ?_
      (tri_zero hC (congrArg Prod.snd h))
    intro i j
    have he := coeff_grade A (pos C i) (neg C j)
    rw [S_pos,S_neg,hd,neg_neg,one_mul] at he
    change C.B (A.val (pos C i)) (-neg C j) = C.B (A.val (pos C i)) (neg C j) at he
    rw [map_neg] at he
    exact neg_eq_self.mp he
  have hp : posDim C = R.p := congrArg Prod.fst hC.signature
  have hq : negDim C = R.q := congrArg Prod.snd hC.signature
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,finrank_pi,finrank_pi,hp,hq] at h
  exact h

end BMSZ.Analysis.Polar.Lie
