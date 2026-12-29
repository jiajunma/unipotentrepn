import CombUnipotent.Theory.JAMSRealPair

/-! # Arithmetic in the real and imaginary tangent coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem pair_expansion_add {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] (i : R →+
    L) (x y u v : R) :
    pairExpansion i (x,y) + pairExpansion i (u,v) = pairExpansion i (x+u,y+v) := by
  simp only [pairExpansion, map_add, smul_add]
  abel

theorem pair_expansion_smul {R : Type} [LieRing R] [LieAlgebra ℝ R] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] (i : R →+ L) (his : ∀ (a : ℝ) (x : R), i (a • x) = (a : ℂ) • i x) (z : ℂ) (x y
    : R) :
    z • pairExpansion i (x,y) = pairExpansion i (z.re • x - z.im • y, z.im • x + z.re • y) := by
  change z • (i x + Complex.I • i y) =
    i (z.re • x - z.im • y) + Complex.I • i (z.im • x + z.re • y)
  conv_lhs => rw [← Complex.re_add_im z, add_smul]
  simp only [map_add, map_sub, his, smul_add, smul_smul, mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_smul, mul_comm Complex.I]
  abel

theorem pair_expansion_lie {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] (i : R →+
    L) (hib : ∀ x y : R, i ⁅x,y⁆ = ⁅i x,i y⁆) (x y u v : R) :
    ⁅pairExpansion i (x,y),pairExpansion i (u,v)⁆ = pairExpansion i (⁅x,u⁆ - ⁅y,v⁆, ⁅x,v⁆ +
      ⁅y,u⁆) := by
  simp only [pairExpansion, map_add, map_sub, hib, add_lie, lie_add, smul_lie,
    lie_smul, smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
  abel

theorem pair_extension_eval {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] {M :
    Type} [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M) (hi : Function.Bijective
    (pairExpansion i)) (x y : R) :
    pairExtension i d hi (pairExpansion i (x,y)) = pairExpansion d (x,y) := by
  unfold pairExtension
  exact congrArg (pairExpansion d)
    ((Equiv.ofBijective (pairExpansion i) hi).symm_apply_apply (x, y))

theorem pair_extension_real {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] {M :
    Type} [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M) (hi : Function.Bijective
    (pairExpansion i)) (x : R) :
    pairExtension i d hi (i x) = d x := by
  have h : (Equiv.ofBijective (pairExpansion i) hi) (x, 0) = i x := by
    change pairExpansion i (x, 0) = i x
    simp [pairExpansion]
  unfold pairExtension
  rw [← h, Equiv.symm_apply_apply]
  simp [pairExpansion]

end BMSZ.Theory.Paper.JAMS.Family
