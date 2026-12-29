import CombUnipotent.Analytic.SpecialCoordinates

/-! # The special linear group as a retract of the unit group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix.SpecialLinearGroup

theorem special_row_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Continuous (specialRow (ι := ι) i) := by
  have h_inv : Continuous (fun g : Matrix.GeneralLinearGroup ι ℂ => g.inv) :=
    Units.continuous_coe_inv
  have h_det : Continuous (fun g : Matrix.GeneralLinearGroup ι ℂ => g.inv.det) :=
    h_inv.matrix_det
  have h_left : Continuous (fun g : Matrix.GeneralLinearGroup ι ℂ => detStep i g.inv.det) :=
    (det_step_continuous i).comp h_det
  have h_val : Continuous (fun g : Matrix.GeneralLinearGroup ι ℂ => g.val) :=
    Units.continuous_val
  unfold specialRow
  exact h_left.mul h_val

theorem special_retract_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Continuous (specialRetract (ι := ι) i) := by
  have h : Continuous (fun g : Matrix.GeneralLinearGroup ι ℂ ↦ g.inv) :=
    Units.continuous_coe_inv
  have hs : Continuous (specialRow i) := by
    unfold specialRow
    exact ((det_step_continuous i).comp (Continuous.matrix_det h)).mul
      Units.continuous_val
  exact hs.subtype_mk (fun g => special_row_det i g)

theorem special_retract_left {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Function.LeftInverse (specialRetract i) (toGL : Matrix.SpecialLinearGroup ι ℂ →
      Matrix.GeneralLinearGroup ι ℂ) := by
  intro s
  apply Subtype.ext
  exact special_row_restrict i s

theorem special_retract_surj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Function.Surjective (specialRetract (ι := ι) i) := by
  intro s
  refine ⟨Matrix.SpecialLinearGroup.toGL s, ?_⟩
  apply Subtype.ext
  exact special_row_restrict i s

theorem special_retract_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g :
    Matrix.GeneralLinearGroup ι ℂ) (s : Matrix.SpecialLinearGroup ι ℂ) :
    specialRetract i g = s ↔ g.val = detStep i g.val.det * s.val := by
  constructor
  · intro h
    subst s
    exact (special_row_recover i g).symm
  · intro h
    apply Subtype.ext
    change specialRow i g = s.val
    have hdet : g.inv.det * g.val.det = 1 := by
      rw [← Matrix.det_mul, g.inv_val, Matrix.det_one]
    unfold specialRow
    calc
      detStep i g.inv.det * g.val =
          detStep i g.inv.det * (detStep i g.val.det * s.val) :=
        congrArg (fun x => detStep i g.inv.det * x) h
      _ = (detStep i g.inv.det * detStep i g.val.det) * s.val :=
        (mul_assoc _ _ _).symm
      _ = detStep i (g.inv.det * g.val.det) * s.val := by
        rw [← det_step_mul]
      _ = s.val := by
        rw [hdet, det_step_one, one_mul]

theorem special_coordinates_inj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Function.Injective (detCoordinates (ι := ι) i) := by
  intro g h hgh
  apply Units.ext
  have hrow : specialRow i g = specialRow i h := by
    exact congrArg (fun s : Matrix.SpecialLinearGroup ι ℂ => s.val)
      (congrArg Prod.fst hgh)
  have hdet : Matrix.GeneralLinearGroup.det g = Matrix.GeneralLinearGroup.det h :=
    congrArg Prod.snd hgh
  have hdetval : g.val.det = h.val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply g,
      ← Matrix.GeneralLinearGroup.val_det_apply h]
    exact congrArg Units.val hdet
  calc
    g.val = detStep i g.val.det * specialRow i g := (special_row_recover i g).symm
    _ = detStep i h.val.det * specialRow i h := by rw [hdetval, hrow]
    _ = h.val := special_row_recover i h

theorem special_coordinates_section {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (s :
    Matrix.SpecialLinearGroup ι ℂ) :
    detCoordinates i (toGL s) = (s, 1) := by
  apply Prod.ext
  · exact Subtype.ext (special_row_restrict i s)
  · exact coeToGL_det s

theorem special_det_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Matrix.GeneralLinearGroup
    ι ℂ} (hg : Matrix.GeneralLinearGroup.det g = 1) (i : ι) :
    toGL (specialRetract i g) = g := by
  apply Units.ext
  change detStep i g.inv.det * g.val = g.val
  have hdet : g.inv.det = 1 := by
    have h := congrArg Units.val
      ((map_inv Matrix.GeneralLinearGroup.det g).trans (by rw [hg, inv_one]))
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using h
  rw [hdet, det_step_one, one_mul]

theorem special_row_equivariant {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g :
    Matrix.GeneralLinearGroup ι ℂ) (s : Matrix.SpecialLinearGroup ι ℂ) :
    specialRetract i (g * toGL s) = specialRetract i g * s := by
  have hdet : (g * toGL s).inv.det = g.inv.det := by
    have h : Matrix.GeneralLinearGroup.det (g * toGL s)⁻¹ =
        Matrix.GeneralLinearGroup.det g⁻¹ := by
      rw [map_inv, map_inv, map_mul, coeToGL_det, mul_one]
    have hv : (Matrix.GeneralLinearGroup.det (g * toGL s)⁻¹).val =
        (Matrix.GeneralLinearGroup.det g⁻¹).val :=
      congrArg (fun u : ℂˣ => u.val) h
    rw [Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.val_det_apply] at hv
    exact hv
  apply Subtype.ext
  change detStep i (g * toGL s).inv.det * (g.val * s.val) =
    detStep i g.inv.det * g.val * s.val
  rw [hdet, mul_assoc]

end BMSZ.Counting.Analytic
