import CombUnipotent.Symmetric.MarkedRayRates
import CombUnipotent.Symmetric.MarkedRayLinear

/-! # Complex linear extension of a functional on a real form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Complexification

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L]
  {R : LieSubalgebra ℝ L} (h : IsForm R) (D : R →ₗ[ℝ] ℂ)

def partsEquiv : (R × R) ≃ L := Equiv.ofBijective (fun p ↦ mix p.1 p.2) h

theorem parts_mix (v w : R) : (partsEquiv h).symm (mix v w) = (v, w) :=
  (partsEquiv h).symm_apply_apply (v, w)

def mixValue (z : L) : ℂ :=
  D ((partsEquiv h).symm z).1 + Complex.I * D ((partsEquiv h).symm z).2

theorem mixValue_apply (v w : R) :
    mixValue h D (mix v w) = D v + Complex.I * D w := by
  rw [mixValue, parts_mix]

variable [IsScalarTower ℝ ℂ L]

def extendRealDual : Dual ℂ L where
  toFun := mixValue h D
  map_add' z t := by
    obtain ⟨x, y, rfl⟩ := h.parts z
    obtain ⟨v, w, rfl⟩ := h.parts t
    rw [mix_add, mixValue_apply, mixValue_apply, mixValue_apply, dualMix_add]
  map_smul' c z := by
    obtain ⟨x, y, rfl⟩ := h.parts z
    change mixValue h D (c • mix x y) = c • mixValue h D (mix x y)
    rw [mix_smul, mixValue_apply, mixValue_apply, dualMix_smul]

theorem extendRealDual_apply (v : R) : extendRealDual h D v.val = D v := by
  change mixValue h D v.val = D v
  rw [← mix_real v, mixValue_apply, map_zero, mul_zero, add_zero]

include h in
theorem unique_extension :
    ∃! f : Dual ℂ L, ∀ v : R, f v.val = D v :=
  ⟨extendRealDual h D, extendRealDual_apply h D, fun _ he ↦
    realForm_dual_ext h fun v ↦ (he v).trans (extendRealDual_apply h D v).symm⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
