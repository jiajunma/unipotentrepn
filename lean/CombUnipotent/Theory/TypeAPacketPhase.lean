import CombUnipotent.Theory.TypeAPacketSign

/-! # Determinant coordinates of the unitary Levi subgroup -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Covariant.Signature GoodUnitary Matrix

namespace Witt
variable {b : DualPart} {pq rs : Signs}

def normalize : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / ‖(z : ℂ)‖)
    (div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)))
  map_one' := by ext1; simp
  map_mul' z w := by
    ext1
    simp only [Units.val_mul,Units.val_mk0,norm_mul,Complex.ofReal_mul,mul_div_mul_comm]

def angular (b : DualPart) : GLc b →* ℂˣ := normalize.comp GeneralLinearGroup.det

theorem angular_apply (a : GLc b) :
    (angular b a : ℂ) = a.val.det / ‖a.val.det‖ := rfl

theorem angular_sq (a : GLc b) :
    (angular b a : ℂ) ^ 2 = a.val.det / conj a.val.det := by
  rw [angular_apply,div_pow,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,pow_two]
  exact mul_div_mul_left _ _ (GeneralLinearGroup.det_ne_zero a)

abbrev Basis (b : DualPart) (rs : Signs) :=
  Slots b ⊕ (Axis (false,rs) ⊕ Slots b)

/-- The ordinary parabolic in a Witt basis has diagonal blocks
a, h and the conjugate transpose of the inverse of a. -/
structure Chart (b : DualPart) (pq rs : Signs) where
  Q : Subgroup (group (false,pq))
  linear : Q →* GLc b
  residual : Q →* group (false,rs)
  e : Axis (false,pq) ≃ Basis b rs
  change : (Sq (false,pq))ˣ
  blocks (q : Q) : ∃ (U : Matrix (Slots b) (Axis (false,rs) ⊕ Slots b) ℂ)
      (V : Matrix (Axis (false,rs)) (Slots b) ℂ),
    reindex e e ((change⁻¹).val * projection _ q.val * change.val) =
      fromBlocks (linear q).val U 0
        (fromBlocks (projection _ (residual q)) V 0 (conjTranspose ((linear q)⁻¹).val))

namespace Chart
variable (D : Chart b pq rs)

theorem determinant (q : D.Q) :
    (projection _ q.val).det =
      (angular b (D.linear q) : ℂ) ^ 2 * (projection _ (D.residual q)).det := by
  have h : ((D.change⁻¹).val * projection _ q.val * D.change.val).det =
      (projection _ q.val).det := by
    rw [det_mul,det_mul,mul_right_comm,← det_mul,Units.inv_mul,det_one,one_mul]
  have hi : ((D.linear q)⁻¹).val.det = ((D.linear q).val.det)⁻¹ := by
    change (GeneralLinearGroup.det ((D.linear q)⁻¹) : ℂ) = _
    rw [map_inv,Units.val_inv_eq_inv_val]
    rfl
  obtain ⟨U,V,hb⟩ := D.blocks q
  rw [← h,← det_reindex_self D.e,hb,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,
    det_conjTranspose,Complex.star_def,hi,map_inv₀,angular_sq,div_eq_mul_inv]
  ring

end Chart
end Witt

end BMSZ.Theory.TypeAPacket
