import CombUnipotent.AC.RelativeCokernel
import CombUnipotent.Howe.BalancedAxes

/-! # The noncompact directions and the diagonal action on two pair modules -/

noncomputable section
namespace BMSZ.AC.Relative
open Module TensorProduct Representation
open Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

def axis (Q : ClassicalSpace V) : Q.p →ₗ[ℂ] Q.g :=
  Q.p.subtype.codRestrict Q.g fun B ↦ B.prop.1

def adjoint (s : Cover G Q) : Representation ℂ G Q.p where
  toFun g := (s.rep g).conj.toLinearMap.restrict fun _ h ↦ Q.conj_mem_p (s.compact g) h
  map_one' := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change (s.rep 1).conj B.val = B.val
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change (s.rep (g*k)).conj B.val = (s.rep g).conj ((s.rep k).conj B.val)
    rw [map_mul]
    rfl

variable (M : HC s X) (N : HC s Y)

def diagonal : Q.g →ₗ[ℂ] End ℂ (X ⊗[ℂ] Y) :=
  (LinearMap.rTensorHom Y).comp M.D + (LinearMap.lTensorHom X).comp N.D

theorem diagonal_apply (B : Q.g) (x : X) (y : Y) :
    diagonal M N B (x ⊗ₜ[ℂ] y) = M.D B x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] N.D B y := rfl

def pair : Operators G Q.p (X ⊗[ℂ] Y) where
  adj := adjoint s
  coeff := Representation.tprod M.K N.K
  act := (diagonal M N).comp (axis Q)
  cov g B z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change TensorProduct.map (M.K g) (N.K g) (diagonal M N (axis Q B) (x ⊗ₜ[ℂ] y)) =
        diagonal M N (axis Q (adjoint s g B)) (M.K g x ⊗ₜ[ℂ] N.K g y)
      rw [diagonal_apply,map_add,map_tmul,map_tmul,M.cov,N.cov,diagonal_apply]
      rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

theorem pair_compact (g : G) (x : X) (y : Y) :
    (pair M N).coeff g (x ⊗ₜ[ℂ] y) = M.K g x ⊗ₜ[ℂ] N.K g y := rfl

theorem pair_lie (B : Q.p) (x : X) (y : Y) :
    (pair M N).act B (x ⊗ₜ[ℂ] y) =
      M.D (axis Q B) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] N.D (axis Q B) y := rfl

end BMSZ.AC.Relative
