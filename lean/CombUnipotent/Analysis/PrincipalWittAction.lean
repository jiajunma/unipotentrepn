import CombUnipotent.Analysis.PrincipalWittForm

/-!
# Quaternionic isometries acting by congruence

For J alternating the doubled root is real. For J symmetric the
doubled root consists of the pure imaginary quaternions.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt Plane Polar

variable {d : ℕ} (P : Axis d)

def Axis.upper (t : ℝ) (z : Coord d) : Mat :=
  ((center (exp t),exp t • P.put z),(0,center (exp (-t))))

theorem Axis.action_upper (t : ℝ) (z : Coord d) (v : X d) :
    (P.extract (congruence (P.upper t z) (P.embed v))).2 =
      (exp (-(2*t))*v.2.1,v.2.1 • z+v.2.2) := by
  let Q := congruence (P.upper t z) (P.embed v)
  have h₁ : Q.2.2 = center (exp (-(2*t))*v.2.1) := by
    simp only [Q,congruence,upper,embed,herm,prod,starM,adj_zero,adj_center,
      zero_mul,mul_zero,zero_add,mul_center,smul_smul]
    rw [center_eq,center_eq,smul_smul]
    rw [show -(2*t) = -t + -t by ring,exp_add]
    ring_nf
  have h₂ : Q.1.2 = P.put (v.2.1 • z+v.2.2) := by
    simp only [Q,congruence,upper,embed,herm,prod,starM,adj_zero,adj_center,mul_zero,
      zero_add,map_add,map_smul]
    rw [mul_center,center_mul,mul_center,smul_comm v.2.1 (exp t),← smul_add,
      smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul,add_comm]
  change (Q.2.2.1.re,P.get Q.1.2) = _
  rw [h₁,h₂,P.read]
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}

structure Matrices (B K : Subgroup G) (P : Axis d) where
  mat : G → Mat
  cont : Continuous mat
  one : mat 1 = unit
  mul : ∀ g h, mat (g*h) = prod (mat g) (mat h)
  iso : ∀ g, Preserves P (mat g)
  compact : ∀ g, g ∈ K ↔ prod (mat g) (starM (mat g)) = unit
  param : Chart d → B
  onto : Function.Surjective param
  cont_param : Continuous param
  upper : ∀ t z, mat (param (t,z)) = P.upper t z

namespace Matrices
variable {P} (A : Matrices B K P)

def act : G →* (X d →ₗ[ℝ] X d) where
  toFun g := {
    toFun := fun v ↦ P.extract (congruence (A.mat g) (P.embed v))
    map_add' := by
      intro v w
      apply P.injective
      rw [(A.iso _).stable,P.embed_add,congr_add,P.embed_add,
        (A.iso _).stable,(A.iso _).stable]
    map_smul' := by
      intro c v
      apply P.injective
      rw [(A.iso _).stable,P.embed_smul,congr_smul,RingHom.id_apply,
        P.embed_smul,(A.iso _).stable]
  }
  map_one' := by
    apply LinearMap.ext
    intro v
    change P.extract (congruence (A.mat 1) (P.embed v)) = v
    rw [A.one,congr_unit,P.left]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro v
    change P.extract (congruence (A.mat (g*h)) (P.embed v)) =
      P.extract (congruence (A.mat g)
        (P.embed (P.extract (congruence (A.mat h) (P.embed v)))))
    rw [A.mul,congr_prod,(A.iso _).stable]

theorem act_eq (g : G) (v : X d) :
    A.act g v = P.extract (congruence (A.mat g) (P.embed v)) := rfl

theorem base_eq (g : G) : P.embed (A.act g base) = prod (A.mat g) (starM (A.mat g)) := by
  rw [A.act_eq,(A.iso _).stable,P.base_eq,congruence,prod_unit]

def plane : Plane.Data B K d where
  act := A.act
  preserve g v := (A.iso g).norm_eq v
  forward g := by
    rw [A.act_eq,P.base_eq]
    exact (A.iso _).positive
  cont_base := by
    simp_rw [A.act_eq,P.base_eq]
    exact P.extract_cont.comp (congr_cont.comp A.cont)
  stabilizer g := by
    rw [A.compact,← A.base_eq,← P.base_eq,P.injective.eq_iff]
  param := A.param
  onto := A.onto
  cont := A.cont_param
  matrix t z v := by rw [A.act_eq,A.upper,P.action_upper]

end Matrices
end BMSZ.Analysis.Principal.Model.QMat
