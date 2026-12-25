import CombUnipotent.Classical.Trace
import CombUnipotent.Classical.Models
import Mathlib.Tactic.LinearCombination

/-!
# Differential of the determinant of the polarization

The target group acts by precomposition with the inverse, the source by
postcomposition. Computing the trace of these infinitesimal actions on the
minus polarization determines both signs in the vacuum weight calculation.
-/

noncomputable section

open LinearMap
open scoped TensorProduct

namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Left and right multiplication on Hom. -/
def homEnd (A : Module.End ℂ V) (B : Module.End ℂ W) : Module.End ℂ (V →ₗ[ℂ] W) where
  toFun f := B.comp (f.comp A)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp

theorem homEnd_mul (A X : Module.End ℂ V) (B Y : Module.End ℂ W) :
    homEnd A B * homEnd X Y = homEnd (X * A) (B * Y) := rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem trace_homEnd (A : Module.End ℂ V) (B : Module.End ℂ W) :
    trace ℂ _ (homEnd A B) = trace ℂ V A * trace ℂ W B := by
  let e := dualTensorHomEquiv ℂ V W
  have he : homEnd A B = e.conj (TensorProduct.map A.dualMap B) := by
    apply LinearMap.ext
    intro f
    obtain ⟨z, rfl⟩ := e.surjective f
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul φ w =>
      rw [TensorProduct.map_tmul]
      ext x
      change B (dualTensorHom ℂ V W (φ ⊗ₜ[ℂ] w) (A x)) =
        dualTensorHom ℂ V W (A.dualMap φ ⊗ₜ[ℂ] B w) x
      rw [dualTensorHom_apply, dualTensorHom_apply, map_smul, dualMap_apply]
  rw [he, trace_conj', trace_tensorProduct', dualMap_def, trace_transpose']

/-- Compute a restricted trace using the projector (1 + Q)/2. -/
private theorem trace_fixed (Q : Module.End ℂ V) (hq : ∀ x, Q (Q x) = x)
    (U : Submodule ℂ V) (hu : ∀ x, x ∈ U ↔ Q x = x)
    (A : Module.End ℂ V) (ha : ∀ x ∈ U, A x ∈ U) :
    2 * trace ℂ U (A.restrict ha) = trace ℂ V A + trace ℂ V (A * Q) := by
  let P : V →ₗ[ℂ] U := LinearMap.codRestrict U (1 + Q : Module.End ℂ V) (by
    intro x
    rw [hu, LinearMap.add_apply, Module.End.one_apply, map_add, hq, add_comm])
  have ht : P.comp (A.comp U.subtype) = (2 : ℂ) • A.restrict ha := by
    ext x
    change A x + Q (A x) = (2 : ℂ) • A x
    rw [(hu _).mp (ha x x.property), two_smul]
  have hv : (A.comp U.subtype).comp P = A + A * Q := by
    ext x
    exact map_add A x (Q x)
  have h := trace_comp_comm' (A.comp U.subtype) P
  rw [ht, hv, map_smul, smul_eq_mul, map_add] at h
  exact h

variable (C : ClassicalSpace V) (D : ClassicalSpace W)

theorem trace_g {A : Module.End ℂ V} (ha : A ∈ C.g) : trace ℂ V A = 0 := by
  have he : -A = C.bilAdjoint C A := by
    apply C.bilAdjoint_unique
    intro x y
    rw [LinearMap.neg_apply, map_neg]
    exact eq_neg_of_add_eq_zero_left (ha x y)
  have ht := C.trace_bilAdjoint A
  rw [← he, map_neg] at ht
  exact neg_eq_self.mp ht

omit [FiniteDimensional ℂ V] in
private theorem fixed_positive (x : V) :
    x ∈ Module.End.eigenspace C.S 1 ↔ C.S x = x := by
  rw [Module.End.mem_eigenspace_iff, one_smul]

theorem trace_S :
    trace ℂ V C.S = (C.gradingSignature.1 : ℂ) - C.gradingSignature.2 := by
  have h := trace_fixed C.S C.S_sq _ C.fixed_positive 1 (fun _ hx ↦ hx)
  have h1 : (1 : Module.End ℂ V).restrict
      (p := Module.End.eigenspace C.S 1) (q := Module.End.eigenspace C.S 1)
      (fun _ hx ↦ hx) = 1 := rfl
  rw [h1, trace_one, trace_one, one_mul, ← C.gradingSignature_sum, Nat.cast_add] at h
  change 2 * (C.gradingSignature.1 : ℂ) = _ at h
  linear_combination -h

section Actions

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem S_comm_of_mem_k {A : Module.End ℂ V} (ha : A ∈ C.k) (x : V) :
    C.S (A x) = A (C.S x) := by
  simpa only [C.theta_apply, C.S_sq] using DFunLike.congr_fun (C.mem_k.mp ha).2 (C.S x)

/-- Infinitesimal action on the positive graded piece. -/
def positiveAction (A : C.k) : Module.End ℂ (Module.End.eigenspace C.S 1) :=
  A.val.restrict (by
    intro x hx
    rw [C.fixed_positive] at hx ⊢
    rw [C.S_comm_of_mem_k A.property, hx])

/-- The involution whose fixed space is the corrected polarization. -/
def polarInvolution : Module.End ℂ (V →ₗ[ℂ] W) := -homEnd C.S D.S

theorem polarInvolution_sq (f : V →ₗ[ℂ] W) :
    C.polarInvolution D (C.polarInvolution D f) = f := by
  ext x
  change -D.S (-D.S (f (C.S (C.S x)))) = f x
  rw [map_neg, C.S_sq, D.S_sq, neg_neg]

theorem fixed_polarization (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    f ∈ C.polarization D ↔ C.polarInvolution D f = f := by
  rw [C.mem_polarization_iff D hd]
  constructor
  · intro h
    ext x
    change -D.S (f (C.S x)) = f x
    rw [h, C.S_sq, neg_neg]
  · intro h x
    have hx := DFunLike.congr_fun h (C.S x)
    change -D.S (f (C.S (C.S x))) = f (C.S x) at hx
    rw [C.S_sq] at hx
    exact neg_eq_iff_eq_neg.mp hx

/-- The target differentiates the inverse on the right of f. -/
def targetAction (hd : C.IsHoweDual D) (A : C.k) : Module.End ℂ (C.polarization D) :=
  (-homEnd A.val (1 : Module.End ℂ W)).restrict (by
    intro f hf
    rw [C.mem_polarization_iff D hd] at hf ⊢
    intro x
    change D.S (-(f (A.val x))) = -(-(f (A.val (C.S x))))
    rw [map_neg, hf, C.S_comm_of_mem_k A.property])

/-- The source acts on the left of f. -/
def sourceAction (hd : C.IsHoweDual D) (B : D.k) : Module.End ℂ (C.polarization D) :=
  (homEnd (1 : Module.End ℂ V) B.val).restrict (by
    intro f hf
    rw [C.mem_polarization_iff D hd] at hf ⊢
    intro x
    change D.S (B.val (f x)) = -B.val (f (C.S x))
    rw [D.S_comm_of_mem_k B.property, hf, map_neg])

end Actions

theorem trace_positiveAction (A : C.k) :
    2 * trace ℂ _ (C.positiveAction A) = trace ℂ V (A.val * C.S) := by
  unfold positiveAction
  rw [trace_fixed C.S C.S_sq _ C.fixed_positive, C.trace_g (C.mem_k.mp A.property).1,
    zero_add]

/-- The differential of det X on the target is (p' − q') times the trace
on its positive piece, the +i piece of L when d = −1. -/
theorem trace_targetAction (hd : C.IsHoweDual D) (A : C.k) :
    trace ℂ _ (C.targetAction D hd A) =
      ((D.gradingSignature.1 : ℂ) - D.gradingSignature.2) * trace ℂ _ (C.positiveAction A) := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  unfold targetAction
  rw [trace_fixed _ (C.polarInvolution_sq D) _ (C.fixed_polarization D hd),
    polarInvolution]
  have hm : -homEnd A.val (1 : Module.End ℂ W) * -homEnd C.S D.S =
      homEnd (C.S * A.val) D.S := by
    ext f x
    exact neg_neg (D.S (f (C.S (A.val x))))
  rw [hm, map_neg, trace_homEnd, trace_homEnd,
    C.trace_g (C.mem_k.mp A.property).1, zero_mul, neg_zero, zero_add,
    trace_mul_comm, ← C.trace_positiveAction, D.trace_S]
  ring

/-- The source has the opposite sign, q − p. -/
theorem trace_sourceAction (hd : C.IsHoweDual D) (B : D.k) :
    trace ℂ _ (C.sourceAction D hd B) =
      ((C.gradingSignature.2 : ℂ) - C.gradingSignature.1) * trace ℂ _ (D.positiveAction B) := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  unfold sourceAction
  rw [trace_fixed _ (C.polarInvolution_sq D) _ (C.fixed_polarization D hd),
    polarInvolution]
  have hm : homEnd (1 : Module.End ℂ V) B.val * -homEnd C.S D.S =
      -homEnd C.S (B.val * D.S) := by
    ext f x
    exact map_neg B.val (D.S (f (C.S x)))
  rw [hm, map_neg, trace_homEnd, trace_homEnd,
    D.trace_g (D.mem_k.mp B.property).1, mul_zero, zero_add,
    ← D.trace_positiveAction, C.trace_S]
  ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The middle involution of Lemma 8.21 fixes the annihilation polarization. -/
theorem polarInvolution_eq (hd : C.IsHoweDual D) :
    C.polarInvolution D = Complex.I • C.homL D := by
  ext f x
  change -D.S (f (C.S x)) = Complex.I • (C.homL D f x)
  rw [C.homL_apply_grading D hd, smul_smul, Complex.I_mul_I, neg_one_smul]

theorem trace_targetAction_zero (hd : C.IsHoweDual D) (hc : C.d = 1) (A : C.k) :
    trace ℂ _ (C.targetAction D hd A) = 0 := by
  rw [C.trace_targetAction D hd, D.gradingSignature_eq_of_d_neg (by rw [hd.d_eq, hc]),
    sub_self, zero_mul]

theorem trace_sourceAction_zero (hd : C.IsHoweDual D) (hc : C.d = -1) (B : D.k) :
    trace ℂ _ (C.sourceAction D hd B) = 0 := by
  rw [C.trace_sourceAction D hd, C.gradingSignature_eq_of_d_neg hc, sub_self, zero_mul]

/-- Assuming the infinitesimal vacuum identity of Lemma 8.23, the target
weight is the negative half of the difference on the source. -/
theorem vacuum_target (hd : C.IsHoweDual D) (A : C.k) (ζ : ℂ)
    (hv : 2 * ζ = -trace ℂ _ (C.targetAction D hd A)) :
    ζ = -((D.gradingSignature.1 : ℂ) - D.gradingSignature.2) / 2 *
      trace ℂ _ (C.positiveAction A) := by
  rw [C.trace_targetAction D hd] at hv
  linear_combination hv / 2

/-- The same vacuum identity on the source gives the positive half. -/
theorem vacuum_source (hd : C.IsHoweDual D) (B : D.k) (ζ : ℂ)
    (hv : 2 * ζ = -trace ℂ _ (C.sourceAction D hd B)) :
    ζ = ((C.gradingSignature.1 : ℂ) - C.gradingSignature.2) / 2 *
      trace ℂ _ (D.positiveAction B) := by
  rw [C.trace_sourceAction D hd] at hv
  linear_combination hv / 2

end BMSZ.ClassicalSpace
