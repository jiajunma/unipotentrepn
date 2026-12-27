import CombUnipotent.Analysis.PrincipalWittAdjoint

/-!
# The two position polarizations and the commuting actions on the phase space
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt QuaternionAxes
open Heisenberg (Point)

variable {s : Form}

def polarMap (g : Iso s) (a : Point 8) :=
  axis (act g (QuaternionAxes.pack.symm a.q))
    (momentum g (QuaternionAxes.pack.symm a.p)) a.z

theorem polarMap_axis (g : Iso s) (q p : Column) (z : ℝ) :
    polarMap g (axis q p z) = axis (act g q) (momentum g p) z := by
  simp [polarMap,axis]

theorem polarMap_inv (g : Iso s) (a : Point 8) :
    polarMap g⁻¹ (polarMap g a) = a := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj a
  rw [polarMap_axis,polarMap_axis,← act_mul,inv_mul_cancel,act_one]
  have h : contragredient g⁻¹ * contragredient g = 1 := by
    unfold contragredient
    group
  rw [momentum,momentum,← act_mul,h,act_one]

theorem dot_momentum (g : Iso s) (x y : Column) :
    dot (momentum g x) (act g y) = dot x y := by
  rw [dot_comm,dot_invariant,dot_comm]

def sym (g : Iso s) : Point 8 ≃* Point 8 where
  toFun := polarMap g
  invFun := polarMap g⁻¹
  left_inv := polarMap_inv g
  right_inv := by intro a; simpa only [inv_inv] using polarMap_inv g⁻¹ a
  map_mul' x y := by
    obtain ⟨q,p,a,rfl⟩ := axis_surj x
    obtain ⟨r,t,b,rfl⟩ := axis_surj y
    rw [axis_mul,polarMap_axis,polarMap_axis,polarMap_axis,axis_mul,map_add,map_add]
    change axis _ _ (a+b+(dot t q-dot p r)) = axis _ _
      (a+b+(dot (momentum g t) (act g q)-dot (momentum g p) (act g r)))
    rw [dot_momentum,dot_momentum]

theorem sym_axis (g : Iso s) (q p : Column) (z : ℝ) :
    sym g (axis q p z) = axis (act g q) (momentum g p) z := polarMap_axis _ _ _ _

theorem sym_center (g : Iso s) (a : Point 8) : (sym g a).z = a.z := rfl

def reverseCol (s : Form) (x : Column) : Column := (s.axis.sign • x.2,x.1)

theorem reverse_eq (s : Form) (x : Column) : reverseCol s x = act (weyl s)⁻¹ x := by
  rw [act_eq,weyl_inverse]
  simp [reverseCol,applyM,starM,Axis.J,adj_smul,adj_zero,adj_e,zero_mul,mul_smul_left,e_mul]

theorem reverse_momentum (g : Iso s) (x : Column) :
    reverseCol s (momentum g x) = act g (reverseCol s x) := by
  rw [reverse_eq,reverse_eq,momentum,← act_mul,← act_mul,contragredient,
    ← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]

def matrix (s : Form) (a : Point 8) : Mat :=
  let q := QuaternionAxes.pack.symm a.q
  let r := reverseCol s (QuaternionAxes.pack.symm a.p)
  ((pack q.1,pack r.1),(pack q.2,pack r.2))

theorem matrix_axis (s : Form) (q p : Column) (z : ℝ) :
    matrix s (axis q p z) =
      ((pack q.1,pack (reverseCol s p).1),(pack q.2,pack (reverseCol s p).2)) := by
  simp [matrix,axis]

theorem matrix_action (g : Iso s) (a : Point 8) :
    matrix s (sym g a) = prod g.val (matrix s a) := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj a
  rw [sym_axis,matrix_axis,matrix_axis,reverse_momentum]
  simp only [act_eq,applyM,prod,ContinuousLinearEquiv.apply_symm_apply]

theorem matrix_change (a : Point 8) :
    matrix .orthogonal (change a) = starM (matrix .symplectic a) := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj a
  rw [change_axis,matrix_axis,matrix_axis]
  simp only [starM,reverseCol,Form.axis,realAxis,imagAxis,neg_smul,one_smul,neg_neg,pack_bar]

theorem matrix_inj (a b : Point 8) (h : matrix .symplectic a = matrix .symplectic b)
    (hz : a.z = b.z) : a = b := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj a
  obtain ⟨r,t,w,rfl⟩ := axis_surj b
  rw [matrix_axis,matrix_axis] at h
  simp only [reverseCol,Form.axis,imagAxis,one_smul,Prod.mk.injEq,
    pack.injective.eq_iff] at h
  rw [Prod.ext h.1.1 h.2.1,Prod.ext h.2.2 h.1.2,show z = w from hz]

theorem matrix_right (g : Ostar) (a : Point 8) :
    matrix .symplectic (change.symm (sym g (change a))) =
      prod (matrix .symplectic a) (starM g.val) := by
  have e := matrix_change (change.symm (sym g (change a)))
  rw [MulEquiv.apply_symm_apply,matrix_action,matrix_change] at e
  rw [← star_star (matrix _ _),← e,star_prod,star_star]

theorem sym_commute (g : Sp) (h : Ostar) (a : Point 8) :
    sym g (change.symm (sym h (change a))) =
      change.symm (sym h (change (sym g a))) := by
  apply matrix_inj
  · rw [matrix_action,matrix_right,matrix_right,matrix_action,prod_assoc]
  · rfl

end BMSZ.Analysis.Principal.Model.QMat
