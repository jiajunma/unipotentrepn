import CombUnipotent.Howe.WeylDifference
import CombUnipotent.Howe.WeylFinite
import CombUnipotent.Howe.WeylDet

/-! # Alternation of the actual denominator on each finite weight module -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

theorem alternating (q : B.Weight → ℂ)
    (h : ∀ a : R.simples, ∀ μ, q (R.reflect a.val μ) = -q μ)
    (w : R.weyl) (μ : B.Weight) : q (w.val μ) = R.wsign w * q μ := by
  let S : Subgroup R.weyl := {
    carrier := {v | ∀ x, q (v.val x) = R.wsign v * q x}
    one_mem' := by
      intro x
      rw [map_one,one_mul]
      rfl
    mul_mem' := by
      intro v t hv ht x
      change q (v.val (t.val x)) = _
      rw [hv,ht,map_mul,mul_assoc]
    inv_mem' := by
      intro v hv x
      have e := hv (v.val.symm x)
      rw [LinearEquiv.apply_symm_apply] at e
      change q (v.val.symm x) = R.wsign v⁻¹ * q x
      rw [e,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] }
  have hs : Subgroup.closure (Set.range fun a : R.simples ↦ R.reflection a.val) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a,rfl⟩ x
    rw [R.wsign_reflection,neg_one_mul]
    exact h a x
  have e := R.generated R.root_geometry
  unfold Generated at e
  rw [e] at hs
  exact hs (show w ∈ (⊤ : Subgroup R.weyl) by trivial) μ

theorem finite_sign {M : Fibre D.U} {n : ℕ} {b : Basis (Fin n) ℂ M.V}
    {v : Fin n → B.Weight} (he : B.EigenBasis (M := M) b v) (w : R.weyl) (μ : B.Weight) :
    R.denominator (R.profile M) (w.val μ) = R.wsign w * R.denominator (R.profile M) μ :=
  R.alternating _ (fun a ↦ R.denominator_reflect a _ (R.finite_profile_reflect he a)) w μ

end Flag.Roots

end BMSZ.Counting.Continuation.AV
