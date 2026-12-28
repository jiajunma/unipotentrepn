import CombUnipotent.Theory.SiegelBarrierTypes

/-! # Compact orthogonality on the actual smooth induction -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

theorem integrable (x y : L.X) :
    Integrable (fun k ↦ conj (B.compact x k) * B.compact y k) R.dk :=
  ((B.compact x).continuous.star.mul (B.compact y).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def pair : L.X →ₗ⋆[ℂ] Module.Dual ℂ L.X where
  toFun x :=
    { toFun := fun y ↦ ∫ k, conj (B.compact x k) * B.compact y k ∂R.dk
      map_add' := by
        intro y z
        simp only [map_add,add_apply,mul_add]
        exact integral_add (integrable B x y) (integrable B x z)
      map_smul' := by
        intro c y
        simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ mul_left_comm _ _ _) }
  map_add' := by
    intro x z
    ext y
    simp only [map_add,add_apply,add_mul,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.add_apply]
    exact integral_add (integrable B x y) (integrable B z y)
  map_smul' := by
    intro c x
    ext y
    simp only [map_smul,smul_apply,smul_eq_mul,map_mul,mul_assoc,
      LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply]
    rw [integral_const_mul]

theorem definite {x : L.X} (h : pair B x x = 0) : x = 0 := by
  change (∫ k, conj (B.compact x k) * B.compact x k ∂R.dk) = 0 at h
  simp_rw [mul_comm _ (B.compact x _),Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at h
  apply B.inj
  ext1 a
  rw [map_zero]
  change B.compact x a = 0
  by_contra hx
  have hd := (B.compact x).continuous.norm.pow 2
  exact (integral_pos_of_integrable_nonneg_ne_zero (μ := R.dk) (x := a) hd
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).ne' h

theorem shift (a b : R.native.K) (x : L.X) :
    B.compact (L.τ a.val x) b = B.compact x (b*a) := by
  rw [← B.translate,← B.translate x,map_mul,map_mul]
  rfl

theorem adjoint (a : R.native.K) (x y : L.X) :
    pair B (L.τ a.val x) y = pair B x (L.τ (a⁻¹).val y) := by
  change (∫ k, conj (B.compact (L.τ a.val x) k) * B.compact y k ∂R.dk) =
    ∫ k, conj (B.compact x k) * B.compact (L.τ (a⁻¹).val y) k ∂R.dk
  rw [← integral_mul_right_eq_self
    (fun k ↦ conj (B.compact x k) * B.compact (L.τ (a⁻¹).val y) k) a]
  simp only [shift,mul_inv_cancel_right]

end BMSZ.Theory.SiegelBarrier
