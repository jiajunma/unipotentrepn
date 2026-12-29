import CombUnipotent.AC.PBWPoint

/-! # Conjugation on the actual enveloping algebra of skew matrices -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Every component acts on the Lie algebra by matrix conjugation. -/
def adjoint (g : Q.isometryGroup) : matrixLie Q →ₗ⁅ℂ⁆ matrixLie Q where
  toLinearMap :=
    { toFun := fun x ↦ ⟨g.val.conj x.val,Q.conj_mem_g g.prop x.prop⟩
      map_add' := fun x y ↦ Subtype.ext (map_add g.val.conj x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul g.val.conj c x.val) }
  map_lie' := by
    intro x y
    apply Subtype.ext
    change g.val.conj (x.val.comp y.val - y.val.comp x.val) =
      (g.val.conj x.val).comp (g.val.conj y.val) - (g.val.conj y.val).comp (g.val.conj x.val)
    rw [map_sub,LinearEquiv.conj_comp,LinearEquiv.conj_comp]

theorem adjoint_mul (g h : Q.isometryGroup) (x : matrixLie Q) :
    adjoint (g*h) x = adjoint g (adjoint h x) := by
  apply Subtype.ext
  exact LinearMap.ext fun _ ↦ rfl

theorem adjoint_one (x : matrixLie Q) : adjoint (1 : Q.isometryGroup) x = x := by
  apply Subtype.ext
  exact LinearMap.ext fun _ ↦ rfl

def action (g : Q.isometryGroup) : algebra Q →ₐ[ℂ] algebra Q :=
  lift ℂ ((ι ℂ).comp (adjoint g))

theorem action_gen (g : Q.isometryGroup) (x : matrixLie Q) :
    action g (ι ℂ x) = ι ℂ (adjoint g x) :=
  lift_ι_apply ℂ _ x

theorem action_one : action (1 : Q.isometryGroup) = AlgHom.id ℂ _ := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change action (1 : Q.isometryGroup) (ι ℂ x) = ι ℂ x
  rw [action_gen,adjoint_one]

theorem action_mul (g h : Q.isometryGroup) :
    (action g).comp (action h) = action (g*h) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change action g (action h (ι ℂ x)) = action (g*h) (ι ℂ x)
  rw [action_gen,action_gen,action_gen,adjoint_mul]

def twist (g : Q.isometryGroup) : algebra Q ≃ₐ[ℂ] algebra Q :=
  AlgEquiv.ofAlgHom (action g) (action g⁻¹)
    (by rw [action_mul,mul_inv_cancel,action_one]) (by rw [action_mul,inv_mul_cancel,action_one])

theorem twist_gen (g : Q.isometryGroup) (x : matrixLie Q) :
    twist g (ι ℂ x) = ι ℂ (adjoint g x) :=
  action_gen g x

theorem twist_one (u : algebra Q) : twist (1 : Q.isometryGroup) u = u :=
  DFunLike.congr_fun action_one u

theorem twist_mul (g h : Q.isometryGroup) (u : algebra Q) :
    twist (g*h) u = twist g (twist h u) :=
  DFunLike.congr_fun (action_mul g h).symm u

def translate (g : Q.isometryGroup) (J : TwoSidedIdeal (algebra Q)) :
    TwoSidedIdeal (algebra Q) :=
  TwoSidedIdeal.comap (twist g) J

theorem mem_translate (g : Q.isometryGroup) (J : TwoSidedIdeal (algebra Q)) (u : algebra Q) :
    u ∈ translate g J ↔ twist g u ∈ J := TwoSidedIdeal.mem_comap _

/-- Pullback by conjugation, in the same direction as the ideal inverse image. -/
def dual (g : Q.isometryGroup) : Module.End ℂ (Module.Dual ℂ (matrixLie Q)) :=
  (adjoint g).toLinearMap.dualMap

def image (s : Cover G Q) : G →* Q.isometryGroup :=
  s.rep.codRestrict _ (fun k ↦ (s.compact k).1)

end BMSZ.AC.Isometry
