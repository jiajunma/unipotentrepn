import CombUnipotent.Cartans.RealMatrixBMarkedReturn

/-! # Passing from the actual cross orbits to the finite frame table -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

variable [FiniteDimensional ℂ V]

abbrev RealOrbits (C : ClassicalSpace V) (pos : Bool) (e : B ⊕ G ≃ Axis t s r A)
    (o : Axis t s r A ≃ Fin n) :=
  MulAction.orbitRel.Quotient (IntegralWeyl B G) (Actual C pos e o)

variable (a : Place C H t s r A pos) (z : RealOrbits C pos e o)

def orbitEquiv : RealOrbits C pos e o ≃ ParameterOrbits e (Chamber.roots o pos) := by
  refine Quotient.congr (classesEquiv a) ?_
  intro x y
  apply exists_congr
  intro u
  change u • y = x ↔ u • classify y = classify x
  rw [← classify_action,classify_injective.eq_iff]

def toFrames : RealOrbits C pos e o ≃ FrameOrbits e :=
  (orbitEquiv a).trans (onOrbits _ _).symm

theorem match_exists :
    ∃ u : IntegralWeyl B G, u • point z.out.out.param =
      onPoints e (Chamber.roots o pos) (toFrames a z).out.out.point := by
  let d := Chamber.roots o pos
  let y := toFrames a z
  have hz : point z.out.out.param = classify z.out :=
    congrArg classify (Quotient.out_eq _)
  have hy : y.out.out.point = y.out := Quotient.out_eq _
  have hx : Quotient.mk _ (onPoints e d y.out) = orbitEquiv a z :=
    (congrArg (onOrbits e d) (Quotient.out_eq y)).trans (apply_symm_apply _ _)
  have he : (Quotient.mk _ (onPoints e d y.out.out.point) : ParameterOrbits e d) =
      Quotient.mk _ (point z.out.out.param) := by
    rw [hy,hx,hz]
    exact (congrArg (orbitEquiv a) (Quotient.out_eq z)).symm
  exact Quotient.eq.mp he

open Cartans
variable [Fintype B] [Fintype G]

theorem matchRows :
    Nonempty (InducingChange (MulEquiv.refl _)
      (actual (Chamber.covariant o pos) z.out.out.param)
      (toFrames a z).out.out.orbitLine) := by
  obtain ⟨u,hu⟩ := match_exists a z
  exact select _ z.out.out.param _ u hu

end BMSZ.Counting.RealMatrix.TypeBModel
