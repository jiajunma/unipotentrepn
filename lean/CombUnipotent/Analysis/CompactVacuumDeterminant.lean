import CombUnipotent.Analysis.CompactVacuumSplit

/-! # The inverse compact action on the annihilation polarization -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open LinearMap Module

variable (d : C.IsHoweDual D) (a : C.realGroup) (b : D.realGroup)
  (ha : a.val ∈ C.compactGroup) (hb : b.val ∈ D.compactGroup)

theorem compact_inv (ha : a.val ∈ C.compactGroup) : (a⁻¹).val ∈ C.compactGroup :=
  C.compactGroup.inv_mem ha

include d ha hb in
theorem inv_mem (f : V →ₗ[ℂ] W) (hf : f ∈ C.polarization D) :
    homEnd a.val.toLinearMap (b⁻¹).val.toLinearMap f ∈ C.polarization D := by
  rw [C.mem_polarization_iff D d] at hf ⊢
  intro x
  change D.S ((b⁻¹).val (f (a.val x))) = -(b⁻¹).val (f (a.val (C.S x)))
  rw [S_comm D b⁻¹ (compact_inv b hb),hf,S_comm C a ha,map_neg]

/-- The inverse action, sent to $f \mapsto b^{-1} f a$. -/
def inverse (d : C.IsHoweDual D) (a : C.realGroup) (b : D.realGroup)
    (ha : a.val ∈ C.compactGroup) (hb : b.val ∈ D.compactGroup) :
    End ℂ (C.polarization D) :=
  (homEnd a.val.toLinearMap (b⁻¹).val.toLinearMap).restrict (inv_mem d a b ha hb)

theorem inverse_apply (f : C.polarization D) (x) :
    (inverse d a b ha hb f).val x = (b⁻¹).val (f.val (a.val x)) := rfl

theorem inverse_split (f : C.polarization D) :
    split d (inverse d a b ha hb f) =
      LinearMap.prodMap
        (homEnd (posK a ha) (negK b⁻¹ (compact_inv b hb)))
        (homEnd (negK a ha) (posK b⁻¹ (compact_inv b hb))) (split d f) := rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem inverse_det :
    LinearMap.det (inverse d a b ha hb) =
      (LinearMap.det (positive C a) ^ D.gradingSignature.2 *
        LinearMap.det (negative D b⁻¹) ^ C.gradingSignature.1) *
      (LinearMap.det (negative C a) ^ D.gradingSignature.1 *
        LinearMap.det (positive D b⁻¹) ^ C.gradingSignature.2) := by
  rw [det_of_equiv (split d) (inverse_split d a b ha hb),LinearMap.det_prodMap,
      det_homEnd,det_homEnd,posK_det,negK_det,posK_det,negK_det]
  rfl

theorem inv_left (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (hd : C.d = -1) :
    LinearMap.det (inverse d a 1 ha D.compactGroup.one_mem) =
      LinearMap.det (positive C a) ^ ((D.gradingSignature.2:ℤ) - D.gradingSignature.1) := by
  have e : negative D 1 = 1 := LinearMap.ext (plus_add_minus D)
  rw [inverse_det,inv_one,e,CompactLine.positive_one,map_one,one_pow,one_pow,mul_one,mul_one,
    opposite_det C hd a ha]
  have hn : LinearMap.det (positive C a) ≠ 0 := by
    exact left_ne_zero_of_mul_eq_one (complementary_det C hd a ha)
  rw [zpow_sub₀ hn,zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]

theorem inv_right (b : D.realGroup) (hb : b.val ∈ D.compactGroup) (hd : D.d = -1) :
    LinearMap.det (inverse d 1 b C.compactGroup.one_mem hb) =
      LinearMap.det (positive D b) ^ ((C.gradingSignature.1:ℤ) - C.gradingSignature.2) := by
  have e : negative C 1 = 1 := LinearMap.ext (plus_add_minus C)
  rw [inverse_det,e,CompactLine.positive_one,map_one,one_pow,one_pow,one_mul,one_mul,
    opposite_det D hd b⁻¹ (compact_inv b hb),CompactLine.det_inv b hb,inv_inv]
  have hn : LinearMap.det (positive D b) ≠ 0 := by
    exact left_ne_zero_of_mul_eq_one (complementary_det D hd b hb)
  rw [zpow_sub₀ hn,zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]

end Fock
end BMSZ.Analysis.Symplectic.Two
