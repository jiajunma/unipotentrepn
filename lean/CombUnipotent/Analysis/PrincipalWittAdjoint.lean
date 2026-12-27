import CombUnipotent.Analysis.PrincipalWittVector
import CombUnipotent.Analysis.QuaternionAxes

/-!
# Adjoint, cotangent action and compact isometries
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt
open scoped InnerProductSpace

def dot (x y : Column) : ℝ := ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ

theorem dot_comm (x y : Column) : dot x y = dot y x := by
  unfold dot
  rw [real_inner_comm x.1,real_inner_comm x.2]

theorem dot_one (x y : H) : ⟪x,y⟫_ℝ = (mul (adj (pack x)) (pack y)).1.re := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,adj,mul,pack_eq]
  ring

theorem dot_pack (p : Quat) (x y : H) :
    ⟪pack.symm (mul p (pack x)),y⟫_ℝ = ⟪x,pack.symm (mul (adj p) (pack y))⟫_ℝ := by
  rw [dot_one,dot_one,pack.apply_symm_apply,pack.apply_symm_apply,adj_mul,mul_assoc']

theorem adjointM (A : Mat) (x y : Column) :
    dot (applyM A x) y = dot x (applyM (starM A) y) := by
  simp only [applyM,dot,starM,map_add,inner_add_left,inner_add_right,dot_pack]
  ring

variable {s : Form}

def contragredient (g : Iso s) := weyl s * g * (weyl s)⁻¹

theorem weyl_inverse (s : Form) : ((weyl s)⁻¹).val = starM s.axis.J :=
  compact_inv (A := weyl s) (weyl_unitary s)

theorem contragredient_eq (g : Iso s) :
    (contragredient g).val = starM (g⁻¹).val := by
  have he : prod (starM g.val) (contragredient g).val = unit := by
    change prod (starM g.val) (prod (prod s.axis.J g.val) ((weyl s)⁻¹).val) = _
    rw [← prod_assoc,← prod_assoc,g.property.left,weyl_inverse,weyl_unitary]
  calc
    _ = prod (prod (starM (g⁻¹).val) (starM g.val)) (contragredient g).val := by
      rw [← star_prod,show prod g.val (g⁻¹).val = unit from g.property.mul_rev,
        star_unit,unit_prod]
    _ = _ := by rw [prod_assoc,he,prod_unit]

def momentum (g : Iso s) := act (contragredient g)

theorem momentum_eq (g : Iso s) (x : Column) :
    momentum g x = applyM (starM (g⁻¹).val) x := by rw [momentum,act_eq,contragredient_eq]

theorem dot_invariant (g : Iso s) (x y : Column) :
    dot (act g x) (momentum g y) = dot x y := by
  rw [act_eq,momentum_eq,adjointM,← applyM_prod,← star_prod,
    show prod (g⁻¹).val g.val = unit from g.property.rev_mul,star_unit,applyM_unit]

theorem dot_covariance (g : Iso s) (x y : Column) :
    dot (momentum g x) y = dot x (act g⁻¹ y) := by
  rw [act_eq,momentum_eq,adjointM,star_star]

theorem momentum_compact (k : K s) : momentum (k : Iso s) = act (k : Iso s) := by
  apply ContinuousLinearEquiv.ext
  funext x
  rw [momentum_eq,act_eq]
  change applyM (starM (s.reverse k.val.val)) x = _
  rw [compact_inv (A := k.val) k.property,star_star]

theorem dot_compact (k : K s) (x y : Column) :
    dot (act (k : Iso s) x) (act (k : Iso s) y) = dot x y := by
  conv_lhs => rhs; rw [← momentum_compact k]
  exact dot_invariant _ _ _

theorem pack_bar (x : H) : pack (QuaternionAxes.bar x) = adj (pack x) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [adj,pack_eq]

end BMSZ.Analysis.Principal.Model.QMat
