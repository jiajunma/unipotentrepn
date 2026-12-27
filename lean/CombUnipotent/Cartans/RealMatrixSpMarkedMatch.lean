import CombUnipotent.Cartans.RealMatrixSpMarkedReturn
import CombUnipotent.Cartans.RealParameterSpRepresentative

/-! # The actual orbits and their inducing lines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum Standard CartanSp CartanSp.Langlands
variable {t k n : ℕ} {A B G : Type} [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {m : Bool}

variable {e : B ⊕ G ≃ Axis t k A} {o : Axis t k A ≃ Fin n}

abbrev FrameOrbits (m : Bool) (e : B ⊕ G ≃ Axis t k A) :=
  MulAction.orbitRel.Quotient (CartanSp.Cross B G) (Point m e)

abbrev ParameterOrbits (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :=
  MulAction.orbitRel.Quotient (CartanSp.Cross B G) (Classes m e d)

def onOrbits (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :
    FrameOrbits m e ≃ ParameterOrbits m e d := by
  refine Quotient.congr (onPoints m e d) ?_
  intro x y
  exact exists_congr fun u ↦ by simp only [← onPoints_action,(onPoints m e d).injective.eq_iff]

abbrev RealOrbits (C : ClassicalSpace V) (m : Bool) (e : B ⊕ G ≃ Axis t k A)
    (o : Axis t k A ≃ Fin n) :=
  MulAction.orbitRel.Quotient (CartanSp.Cross B G) (Actual C m e o)

variable (a : Standard.Position C H (Chart.realSympl t k A)) (z : RealOrbits C m e o)

def orbitEquiv : RealOrbits C m e o ≃ ParameterOrbits m e (fromSpace o) := by
  refine Quotient.congr (classesEquiv a) ?_
  intro x y
  apply exists_congr
  intro u
  change u • y = x ↔ u • classify y = classify x
  rw [← classify_action,classify_injective.eq_iff]

def toFrames : RealOrbits C m e o ≃ FrameOrbits m e :=
  (orbitEquiv a).trans (onOrbits m _ _).symm

theorem match_exists :
    ∃ u : CartanSp.Cross B G, u • point z.out.out.param =
      onPoints m e (fromSpace o) (toFrames a z).out.out.point := by
  let d := fromSpace o
  let y := toFrames a z
  have hz : point z.out.out.param = classify z.out :=
    congrArg classify (Quotient.out_eq _)
  have hy : y.out.out.point = y.out := Quotient.out_eq _
  have hx : Quotient.mk _ (onPoints m e d y.out) = orbitEquiv a z :=
    (congrArg (onOrbits m e d) (Quotient.out_eq y)).trans (apply_symm_apply _ _)
  have he : (Quotient.mk _ (onPoints m e d y.out.out.point) : ParameterOrbits m e d) =
      Quotient.mk _ (point z.out.out.param) := by
    rw [hy,hx,hz]
    exact (congrArg (orbitEquiv a) (Quotient.out_eq z)).symm
  exact Quotient.eq.mp he

open Cartans
variable [Fintype B] [Fintype G]

theorem matchRows :
    Nonempty (InducingChange (MulEquiv.refl _)
      (actual (fromSpace_covariant o) z.out.out.param)
      (toFrames a z).out.out.orbitLine) := by
  obtain ⟨u,hu⟩ := match_exists a z
  exact select _ z.out.out.param _ u hu

end BMSZ.Counting.RealMatrix.TypeSpModel
