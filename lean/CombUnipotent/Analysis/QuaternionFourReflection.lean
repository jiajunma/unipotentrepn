import CombUnipotent.Analysis.QuaternionFourHermitian
import CombUnipotent.Analysis.PrincipalWittPaired

/-! # A quaternionic isometry fixing the perpendicular hyperplane -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Hermitian

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Datum X}
  (H : Hermitian A)

def ii : Quat := (Complex.I,0)
def jj : Quat := (0,1)

theorem ii_square : mul ii ii = -e := by simp [ii,mul,e]
theorem jj_square : mul jj jj = -e := by simp [jj,mul,e]
theorem adj_ii : adj ii = -ii := by simp [ii,adj]
theorem adj_jj : adj jj = -jj := by simp [jj,adj]
theorem ij : mul ii jj = -mul jj ii := by simp [ii,jj,mul]

theorem inverse (d : Quat) (hd : d ≠ 0) : ∃ q, mul d q = e ∧ mul q d = e := by
  have hh : size d ≠ 0 := fun h ↦ hd (size_zero h)
  refine ⟨(size d)⁻¹ • adj d,?_,?_⟩
  · rw [mul_smul_right,QMat.mul_adj,QMat.center_eq,smul_smul,inv_mul_cancel₀ hh,one_smul]
  · rw [mul_smul_left,QMat.adj_self_mul,QMat.center_eq,smul_smul,inv_mul_cancel₀ hh,one_smul]

/-- The complex eigenspace for right multiplication by i. -/
def Plus (A : Datum X) (x : X) := A.J x = A.R ii x

theorem commute {p : X} (hp : Plus A p) (y : X) :
    H.h p (A.J y) = mul ii (H.h p y) := by
  have h := H.skew p y
  rw [hp,H.left,adj_ii,mul_neg_left,neg_inj] at h
  exact h.symm

theorem invariance (g : A.G) (x y : X) : H.h (g x) (A.J (g y)) = H.h x (A.J y) := by
  apply test
  intro q
  rw [← H.right,← H.right,H.re,H.re,← H.R_J,← H.R_J,← A.comm,A.skew]

def retract (p : X) (q : Quat) : X →ₗ[ℝ] X where
  toFun x := A.R (mul q (H.h p x)) p
  map_add' x y := by rw [H.add,mul_add_right,H.R_add]
  map_smul' t x := by rw [H.smul,mul_smul_right,H.R_scale]; rfl

theorem retract_eq (p : X) (q : Quat) (x : X) :
    H.retract p q x = A.R (mul q (H.h p x)) p := rfl

theorem retract_right (p : X) (q r : Quat) (x : X) :
    H.retract p q (A.R r x) = A.R r (H.retract p q x) := by
  rw [H.retract_eq,H.retract_eq,H.right,H.R_mul,mul_assoc']

theorem retract_J {p : X} {q : Quat} (hp : Plus A p) (hq : mul ii q = mul q ii) (x : X) :
    H.retract p q (A.J x) = A.J (H.retract p q x) := by
  rw [H.retract_eq,H.retract_eq,H.commute hp,H.R_J,hp,H.R_mul,mul_assoc',mul_assoc',hq]

theorem retract_inner {p : X} {q : Quat}
    (hq : mul (mul (adj q) (H.h p p)) q = q + adj q) (x y : X) :
    H.h (H.retract p q x) (H.retract p q y) =
      H.h x (H.retract p q y) + H.h (H.retract p q x) y := by
  rw [H.retract_eq,H.retract_eq,H.left,H.right,H.right,H.left,adj_mul,← H.flip p x]
  have h := congrArg (fun d ↦ mul (H.h x p) (mul d (H.h p y))) hq
  simp only [mul_add_left,mul_add_right,mul_assoc'] at h ⊢
  exact h

def reflection (p : X) (q : Quat) : X →ₗ[ℝ] X := LinearMap.id - H.retract p q

theorem reflection_eq (p : X) (q : Quat) (x : X) :
    H.reflection p q x = x - H.retract p q x := rfl

theorem reflection_iso {p : X} {q : Quat} (hq : mul (mul (adj q) (H.h p p)) q = q + adj q)
    (x y : X) : H.h (H.reflection p q x) (H.reflection p q y) = H.h x y := by
  rw [H.reflection_eq,H.reflection_eq,H.left_sub,H.sub,H.sub,H.retract_inner hq]
  abel

variable [FiniteDimensional ℝ X]

/-- Promote a quaternionic linear Euclidean isometry commuting with the
skew operator to a member of the compact subgroup. -/
def lift (U : X →ₗ[ℝ] X) (hi : ∀ x y, H.h (U x) (U y) = H.h x y)
    (hJ : ∀ x, U (A.J x) = A.J (U x)) (hc : ∀ r x, U (A.R r x) = A.R r (U x)) : A.K := by
  have hin : Function.Injective U := by
    intro x y he
    apply sub_eq_zero.mp
    apply H.positive
    rw [← hi,map_sub,he,sub_self,H.zero]
  let L := (LinearEquiv.ofBijective U
    ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩).toContinuousLinearEquiv
  have hd (x y : X) : A.dot (U x) (U y) = A.dot x y := by rw [← H.re,← H.re,hi]
  refine ⟨⟨(L.toContinuousLinearMap,L.symm.toContinuousLinearMap),
    ⟨L.symm_apply_apply,L.apply_symm_apply,?_,hc⟩⟩,hd⟩
  intro x y
  rw [← hd x (A.J y),hJ]
  rfl

theorem lift_apply (U : X →ₗ[ℝ] X) (hi : ∀ x y, H.h (U x) (U y) = H.h x y)
    (hJ : ∀ x, U (A.J x) = A.J (U x)) (hc : ∀ r x, U (A.R r x) = A.R r (U x)) (x : X) :
    (H.lift U hi hJ hc).val x = U x := rfl

end BMSZ.Analysis.Principal.Model.Witt.Hermitian
