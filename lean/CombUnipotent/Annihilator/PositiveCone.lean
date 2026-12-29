import CombUnipotent.Annihilator.WeightLinkage
import CombUnipotent.Annihilator.PositiveHeight
import CombUnipotent.Annihilator.RootInteger

/-! # Positivity and finite fibres in the monoid of positive roots -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem positive_of_geometry (h : RootGeometry R) : R.PositiveDirection := by
  have := h.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨q,hq,hr,hd⟩ := h.dominant 0
  rw [zero_add] at hr hd
  apply R.normalized (H := R.direction q)
  intro a
  rw [R.direction_eval]
  exact R.pairing_dom (R.lattice_integer hq) hr hd a

theorem total_zero : R.total 0 = 0 := by simp [total]

theorem total_add (m n : R.Exponents) : R.total (m+n) = R.total m + R.total n := by
  simp only [total,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem total_re (m : R.Exponents) (H : B.h) :
    (R.total m H).re = ∑ a, (m a : ℝ) * (a.val H).re := by
  simp only [total,LinearMap.sum_apply,← Nat.cast_smul_eq_nsmul ℂ,
    LinearMap.smul_apply,smul_eq_mul,Complex.re_sum,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]

theorem exponent_le (H : B.h) (he : ∀ a : R.positive, 1 ≤ (a.val H).re) (m : R.Exponents)
    (a : R.positive) : (m a : ℝ) ≤ (R.total m H).re := by
  rw [R.total_re]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (he a)).trans
    (Finset.single_le_sum (f := fun b : R.positive ↦ (m b : ℝ) * (b.val H).re)
      (fun b _ ↦ mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (he b))) (Finset.mem_univ a))

theorem total_pos (H : B.h) (he : ∀ a : R.positive, 1 ≤ (a.val H).re)
    (m : R.Exponents) (hm : m ≠ 0) : 0 < (R.total m H).re := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hm
  have hn : 0 < m a := Nat.pos_of_ne_zero ha
  exact lt_of_lt_of_le (by exact_mod_cast hn : (0:ℝ) < m a) (R.exponent_le H he m a)

theorem total_eq_zero (h : R.PositiveDirection) {m : R.Exponents} :
    R.total m = 0 ↔ m = 0 := by
  obtain ⟨H,he⟩ := h
  refine ⟨fun e ↦ ?_,fun hm ↦ hm.symm ▸ R.total_zero⟩
  by_contra hn
  have hp := R.total_pos H he m hn
  rw [e,LinearMap.zero_apply,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem finite_exponents (h : R.PositiveDirection) (ν : B.Weight) :
    Finite {m // R.total m = ν} := by
  obtain ⟨H,he⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (ν H).re
  have hb (m : {m // R.total m = ν}) (a : R.positive) : m.val a < n := by
    have hu := R.exponent_le H he m.val a
    rw [m.prop] at hu
    exact_mod_cast hu.trans_lt hn
  exact Finite.of_injective (fun m a ↦ (⟨m.val a,hb m a⟩ : Fin n)) fun m k e ↦
    Subtype.ext (funext fun a ↦ congrArg Fin.val (congrFun e a))

theorem antisymm_total (h : R.PositiveDirection) {μ ν : B.Weight}
    (a : ∃ m, ν-μ = R.total m) (b : ∃ n, μ-ν = R.total n) : μ = ν := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  have hz : m+n = 0 := (R.total_eq_zero h).mp (by rw [R.total_add,← hm,← hn]; abel)
  have he : n = 0 := by
    funext i
    have hh : m i + n i = 0 := congrFun hz i
    exact (Nat.add_eq_zero_iff.mp hh).2
  exact sub_eq_zero.mp (hn.trans (by rw [he,R.total_zero]))
end Flag.Roots
end BMSZ.Counting.Continuation.AV
