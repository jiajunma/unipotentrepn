import CombUnipotent.Howe.WeylDeltaMoment
import CombUnipotent.Howe.WeylDualFlip

/-! # The dimension constant in the finite trace identity -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical
set_option maxHeartbeats 900000

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

/-- The parameter denominator with the coroot convention. -/
def corootProduct (μ : B.Weight) : ℂ := ∏ a : R.positive, μ (R.coroot a.val)

theorem corootProduct_ne (μ : B.Weight) (hr : R.RegularWeight μ) :
    R.corootProduct μ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ ↦ hr _ a.prop

variable [Fintype R.weyl]

theorem altMoment_dual (K : D.InvariantForm) (μ ν : B.Weight) (d : ℕ) :
    R.altMoment μ (R.dualElement K ν) d = R.altMoment ν (R.dualElement K μ) d := by
  unfold altMoment
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.inv R.weyl)
    (fun w ↦ R.wsign w * (w.val ν (R.dualElement K μ)) ^ d))
  apply Finset.sum_congr rfl
  intro w _
  change _ = R.wsign w⁻¹ * ((w⁻¹ : R.weyl).val ν (R.dualElement K μ)) ^ d
  rw [R.wsign_inv,R.orbit_dual_flip K w]

/-- At the dual of rho the first denominator coefficient is nonzero. -/
theorem denominator_regular (K : D.InvariantForm) :
    R.altMoment R.rho (R.dualElement K R.rho) (Fintype.card R.positive) ≠ 0 := by
  rw [R.denominator_first]
  refine mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ?_
  refine Finset.prod_ne_zero_iff.mpr fun a _ h ↦ ?_
  apply R.rho_regular _ a.prop
  obtain ⟨c,hc⟩ := R.coroot_form K a
  rw [hc R.rho,h,mul_zero]

theorem denominator_ratio (K : D.InvariantForm) (μ : B.Weight) :
    R.altMoment μ (R.dualElement K R.rho) (Fintype.card R.positive) * R.corootProduct R.rho =
    R.altMoment R.rho (R.dualElement K R.rho) (Fintype.card R.positive) * R.corootProduct μ := by
  rw [R.altMoment_dual K μ,R.denominator_first,R.denominator_first,
    mul_assoc,mul_assoc,corootProduct,corootProduct,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun a _ ↦ R.coroot_cross K a μ R.rho)

theorem convolution_first (H : B.h) (q : ℕ → ℂ) (hq : q 0 = 1) :
    R.convolution H (Fintype.card R.positive) q =
      R.altMoment R.rho H (Fintype.card R.positive) := by
  unfold convolution
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,hq,one_mul,mul_one]
  intro k hk hn
  have hl : k ≤ Fintype.card R.positive := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [R.denominator_lower H _ (by omega),mul_zero,zero_mul]

/-- Recover the dimension from one coefficient in one Cartan direction. -/
theorem trace_dimension (μ : B.Weight) (r : ℂ) (q : B.h → ℕ → ℂ)
    (hq : ∀ H, q H 0 = 1)
    (hm : ∀ H d, R.altMoment μ H d = R.convolution H d (q H) * r) :
    r * R.corootProduct R.rho = R.corootProduct μ := by
  obtain ⟨K⟩ := D.invariant_form B.reductive
  have h := R.denominator_ratio K μ
  rw [hm,R.convolution_first _ _ (hq _),mul_assoc] at h
  exact mul_left_cancel₀ (R.denominator_regular K) h

open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family
variable {f : Family} {n : ℕ} [Fintype (matrixRoots f n).weyl] {η : (matrixFlag f n).Weight}

theorem centralMoment_zero (η : (matrixFlag f n).Weight) (H : (matrixFlag f n).h) :
    centralMoment η H 0 = 1 := by
  rw [centralMoment,pow_zero]
  exact CentralTrace.trace_one (f := f) (n := n) ((matrixRoots f n).canonical.χ η)

theorem finite_dimension {E : Fibre (matrixData f n).U}
    (hq : (matrixRoots f n).IsSimpleQuotient η E)
    [FiniteDimensional ℂ E.V] (hr : (matrixRoots f n).RegularWeight η) :
    (Module.finrank ℂ E.V : ℂ) * (matrixRoots f n).corootProduct (matrixRoots f n).rho =
      (matrixRoots f n).corootProduct η :=
  (matrixRoots f n).trace_dimension η _ (centralMoment η) (centralMoment_zero η)
    (finite_normalized hq hr)

theorem finite_cross {δ : (matrixFlag f n).Weight}
    (hi : δ ∈ (matrixRoots f n).weightGroup)
    (hd : (matrixRoots f n).DominantWeight δ) (H : (matrixFlag f n).h) (d : ℕ) :
    let T := matrixRoots f n
    let μ := δ + T.rho
    T.altMoment μ H d * T.corootProduct T.rho =
      T.convolution H d (centralMoment μ H) * T.corootProduct μ := by
  obtain ⟨E,_,_,_,he⟩ := finite_test_trace hi hd
  dsimp only
  rw [he,mul_assoc,(matrixRoots f n).trace_dimension _ _ (centralMoment _)
    (centralMoment_zero _) he]

end Flag.Roots

end BMSZ.Counting.Continuation.AV
