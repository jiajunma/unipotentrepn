import CombUnipotent.Analysis.HeisenbergHalfDensity
import CombUnipotent.Analysis.HeisenbergLinearLift

/-! # Real symplectic coordinates and their Heisenberg action -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

abbrev PhaseSpace (l : ℕ) := Coord l × Coord l

def alternating (x y : PhaseSpace l) : ℝ := dot y.2 x.1 - dot x.2 y.1

structure Canonical (l : ℕ) where
  act : PhaseSpace l →L[ℝ] PhaseSpace l
  form : ∀ x y, alternating (act x) (act y) = alternating x y

namespace Canonical
open Siegel

variable (E : Canonical l)

theorem injective : Function.Injective E.act := by
  intro x y h
  have hm (z : PhaseSpace l) : alternating x z = alternating y z := by
    rw [← E.form,← E.form y,h]
  exact Prod.ext (dot_ext (fun z ↦ by
    simpa [alternating,dot_comm z] using hm (0,z)))
    (dot_ext (fun z ↦ by simpa [alternating] using hm (z,0)))

def equiv : PhaseSpace l ≃ₗ[ℝ] PhaseSpace l :=
  LinearEquiv.ofInjectiveEndo E.act.toLinearMap E.injective

def point (a : Point l) : Point l :=
  ⟨(E.act (a.q,a.p)).1,(E.act (a.q,a.p)).2,a.z⟩

def sym : Point l ≃* Point l where
  toFun := E.point
  invFun a := ⟨(E.equiv.symm (a.q,a.p)).1,(E.equiv.symm (a.q,a.p)).2,a.z⟩
  left_inv a := by
    have h : E.equiv.symm (E.act (a.q,a.p)) = (a.q,a.p) := E.equiv.symm_apply_apply _
    simp [point,h]
  right_inv a := by
    have h : E.act (E.equiv.symm (a.q,a.p)) = (a.q,a.p) := E.equiv.apply_symm_apply _
    simp [point,h]
  map_mul' a b := by
    have h := E.form (a.q,a.p) (b.q,b.p)
    unfold alternating at h
    simp only [point,Point.mul_def,h,show (a.q+b.q,a.p+b.p) =
      (a.q,a.p) + (b.q,b.p) from rfl,map_add,Prod.fst_add,Prod.snd_add]

def a : Endo l := (ContinuousLinearMap.fst ℝ _ _).comp
  (E.act.comp (ContinuousLinearMap.inl ℝ _ _))
def b : Endo l := (ContinuousLinearMap.fst ℝ _ _).comp
  (E.act.comp (ContinuousLinearMap.inr ℝ _ _))
def c : Endo l := (ContinuousLinearMap.snd ℝ _ _).comp
  (E.act.comp (ContinuousLinearMap.inl ℝ _ _))
def d : Endo l := (ContinuousLinearMap.snd ℝ _ _).comp
  (E.act.comp (ContinuousLinearMap.inr ℝ _ _))

theorem blocks (x y : Coord l) : E.act (x,y) = (E.a x + E.b y,E.c x + E.d y) := by
  rw [show (x,y) = (x,(0:Coord l)) + (0,y) by simp,map_add]
  rfl

theorem ac (x y : Coord l) : dot (E.c x) (E.a y) = dot (E.c y) (E.a x) := by
  simpa [alternating,blocks,sub_eq_zero] using E.form (y,0) (x,0)

theorem bd (x y : Coord l) : dot (E.d x) (E.b y) = dot (E.d y) (E.b x) := by
  simpa [alternating,blocks,sub_eq_zero] using E.form (0,y) (0,x)

theorem da (x y : Coord l) :
    dot (E.d x) (E.a y) - dot (E.c y) (E.b x) = dot x y := by
  simpa [alternating,blocks] using E.form (y,0) (0,x)

def Implements (T : Implementer l) : Prop := ∀ a, T.sym a = E.point a


end Canonical

end BMSZ.Analysis.Heisenberg
