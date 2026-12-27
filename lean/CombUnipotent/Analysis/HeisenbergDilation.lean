import CombUnipotent.Analysis.Heisenberg

/-!
# Diagonal symplectic action and covariance

We allow arbitrary signs and zero parameters. Position and momentum
scale by reciprocal factors, while the center is fixed.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset MeasureTheory

variable {l : ℕ}

theorem dilate_add (w v x : Coord l) :
    dilate (w+v) x = dilate v (dilate w x) := by
  ext i
  simp only [dilate,Pi.add_apply,neg_add,exp_add]
  ring

@[simp] theorem dilate_zero (x : Coord l) : dilate 0 x = x := by
  ext i
  simp [dilate]

theorem dilate_pair (w p q : Coord l) : dot (dilate w p) (dilate (-w) q) = dot p q := by
  refine sum_congr rfl (fun i _ ↦ ?_)
  dsimp [dilate]
  rw [neg_neg,mul_mul_mul_comm,← exp_add,neg_add_cancel,exp_zero,one_mul]

/-- The pullback on the position variables. -/
def coordEquiv (w : Coord l) : Coord l ≃L[ℝ] Coord l where
  toFun := dilate w
  invFun := dilate (-w)
  left_inv x := by rw [← dilate_add,add_neg_cancel,dilate_zero]
  right_inv x := by rw [← dilate_add,neg_add_cancel,dilate_zero]
  map_add' x y := by ext i; simp [dilate,mul_add]
  map_smul' c x := by ext i; simp [dilate,mul_left_comm]
  continuous_toFun := by unfold dilate; fun_prop
  continuous_invFun := by unfold dilate; fun_prop

theorem dilate_vec_add (w x y : Coord l) :
    dilate w (x+y) = dilate w x + dilate w y :=
  map_add (coordEquiv w) x y

theorem dilate_smul (w x : Coord l) (c : ℝ) :
    dilate w (c • x) = c • dilate w x :=
  map_smul (coordEquiv w) c x

/-- The Heisenberg group automorphism attached to the diagonal element. -/
def diagonal (w : Coord l) : Point l ≃* Point l where
  toFun a := ⟨dilate (-w) a.q,dilate w a.p,a.z⟩
  invFun a := ⟨dilate w a.q,dilate (-w) a.p,a.z⟩
  left_inv a := by simp [← dilate_add]
  right_inv a := by simp [← dilate_add]
  map_mul' a b := by simp [Point.mul_def,dilate_vec_add,dilate_pair]

def factor (w : Coord l) : ℂ := (exp (-(∑ i, w i)/2) : ℝ)

/-- The real positive choice of the intertwiner in the Schrödinger model. -/
def scale (w : Coord l) : Model l →L[ℂ] Model l :=
  factor w • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordEquiv w)

theorem scale_apply (w : Coord l) (u : Model l) (x : Coord l) :
    scale w u x = factor w * u (dilate w x) := rfl

@[simp] theorem scale_zero (u : Model l) : scale 0 u = u := by
  ext x
  simp [scale_apply,factor]

theorem scale_add (w w' : Coord l) (u : Model l) :
    scale (w+w') u = scale w (scale w' u) := by
  have h : factor (w+w') = factor w * factor w' := by
    simp only [factor,Pi.add_apply,sum_add_distrib,neg_add,add_div,exp_add,Complex.ofReal_mul]
  ext x
  simp only [scale_apply,h,dilate_add,mul_assoc]

def intertwiner (w : Coord l) : Model l ≃L[ℂ] Model l :=
  ContinuousLinearEquiv.ofContinuousLinearMap (scale w) (scale (-w))
    (by ext1 u; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ← scale_add,add_neg_cancel,scale_zero])
    (by ext1 u; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ← scale_add,neg_add_cancel,scale_zero])

theorem phase_covariance (w : Coord l) (a : Point l) (x : Coord l) :
    phase (diagonal w a) x = phase a (dilate w x) := by
  change a.z + √2 * dot (dilate w a.p) x + dot (dilate w a.p) (dilate (-w) a.q) = _
  rw [dilate_pair,phase]
  have h : dot (dilate w a.p) x = dot a.p (dilate w x) := by
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [dilate]
    ring
  rw [h]

theorem covariance (w : Coord l) (a : Point l) (u : Model l) :
    scale w (rho a u) = rho (diagonal w a) (scale w u) := by
  ext x
  rw [scale_apply,rho_apply,rho_apply,phase_covariance,scale_apply]
  change _ = _ * (_ * u (dilate w (x + √2 • dilate (-w) a.q)))
  rw [dilate_vec_add,dilate_smul,← dilate_add,neg_add_cancel,dilate_zero,mul_left_comm]

theorem schrodinger_eq (w : Coord l) (ζ : ℂ) (u v : Model l) (x : Coord l) :
    schrodinger w ζ u v x = (ζ • scale w u) x * star (v x) := by
  change _ = ζ * scale w u x * star (v x)
  rw [scale_apply,schrodinger,factor,mul_assoc ζ]

end BMSZ.Analysis.Heisenberg
