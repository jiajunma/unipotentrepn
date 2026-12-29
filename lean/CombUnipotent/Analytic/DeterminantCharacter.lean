import CombUnipotent.Analytic.DeterminantDifferential
import CombUnipotent.Analytic.UnitCurveIntegration
import CombUnipotent.Analytic.SpecialInclusion

/-! # The character of a matrix exponential and tangent transport -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem matrix_det_path_at_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {X :
    Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) (g : Matrix.GeneralLinearGroup ι ℂ) (ha : A z =
    g.val) :
    HasDerivAt (fun w ↦ (A w).det) (g.val.det * (g.inv * X).trace) z := by
  have hB : HasDerivAt (fun w : ℂ ↦ g.inv * A w) (g.inv * X) z := by
    exact hd.const_mul g.inv
  have hBz : g.inv * A z = 1 := by
    rw [ha]
    exact g.inv_val
  have h := (det_path_identity_deriv hB hBz).const_mul g.val.det
  simp only [← Matrix.det_mul, ← mul_assoc, g.val_inv, one_mul] at h
  exact h

theorem matrix_det_affine_origin {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ ↦ (1 + t • X).det) X.trace 0 := by
  have hd : HasDerivAt (fun t : ℂ ↦ 1 + t • X) X 0 := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id' (0 : ℂ)).smul_const X).const_add (1 : Matrix ι ι ℂ)
  exact det_path_identity_deriv hd (by simp)

theorem special_path_tangent {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ →
    Matrix.SpecialLinearGroup ι ℂ} {X : Matrix ι ι ℂ} {z : ℂ} (ha : A z = 1) (hd : HasDerivAt (fun
    w ↦ (A w).val) X z) :
    ∃ x : SpecialLie ι, specialIncl x = X := by
  have hdet : HasDerivAt (fun w ↦ ((A w).val).det) X.trace z :=
    det_path_identity_deriv hd (by rw [ha]; rfl)
  have hfun : (fun w ↦ ((A w).val).det) = fun _ : ℂ ↦ (1 : ℂ) :=
    funext fun w ↦ (A w).property
  rw [hfun] at hdet
  have htrace : X.trace = 0 := hdet.unique (hasDerivAt_const z (1 : ℂ))
  exact ⟨⟨X, htrace⟩, rfl⟩

theorem matrix_local_exp_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (h : ∀ᶠ t
    : ℂ in 𝓝 0, (NormedSpace.exp (t • X)).det = 1) :
    X.trace = 0 := by
  have h₁ := det_path_identity_deriv (matrix_exp_line_deriv_zero X)
    (by simp only [zero_smul, NormedSpace.exp_zero])
  have h₂ := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq h
  exact h₁.unique h₂

theorem matrix_trace_path_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {X :
    Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) :
    HasDerivAt (fun w ↦ (A w).trace) X.trace z := by
  let T := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  exact (T.hasFDerivAt (x := A z)).comp_hasDerivAt z hd

theorem matrix_det_same_path_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    {X : Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) (ha : A z = 1) {B : ℂ → Matrix ι ι ℂ} {Y :
    Matrix ι ι ℂ} (he : HasDerivAt B Y z) (hb : B z = 1) (h : (fun w ↦ (A w).det) =ᶠ[𝓝 z] (fun w ↦
    (B w).det)) :
    X.trace = Y.trace := by
  exact (det_path_identity_deriv hd ha).unique ((det_path_identity_deriv he hb).congr_of_eventuallyEq h)

theorem matrix_det_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  have hd : HasDerivAt (unitCurve Matrix.GeneralLinearGroup.det X) X.trace 0 := by
    exact det_path_identity_deriv
      (A := fun z : ℂ ↦ NormedSpace.exp (z • X))
      (matrix_exp_line_deriv_zero X)
      (by simp only [zero_smul, NormedSpace.exp_zero])
  have h := unit_hom_line_of_deriv Matrix.GeneralLinearGroup.det X X.trace hd 1
  rw [one_smul, one_smul] at h
  rw [Complex.exp_eq_exp_ℂ]
  exact congrArg (fun z : ℂˣ ↦ z.val) h

theorem matrix_det_tangent_translate {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    {X : Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) (g : Matrix.GeneralLinearGroup ι ℂ) (ha : A
    z = g.val) (hc : ∀ᶠ w in 𝓝 z, (A w).det = g.val.det) :
    (g.inv * X).trace = 0 := by
  have hd' : HasDerivAt (fun w => g.inv * A w) (g.inv * X) z :=
    hd.const_mul g.inv
  have ha' : g.inv * A z = 1 := by
    rw [ha, g.inv_val]
  have hdet := det_path_identity_deriv hd' ha'
  have hev : (fun w => (g.inv * A w).det) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
    apply Filter.Eventually.mono hc
    intro w hw
    change (g.inv * A w).det = 1
    rw [Matrix.det_mul, hw, ← Matrix.det_mul, g.inv_val, Matrix.det_one]
  exact (hdet.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const z (1 : ℂ))

end BMSZ.Counting.Analytic
