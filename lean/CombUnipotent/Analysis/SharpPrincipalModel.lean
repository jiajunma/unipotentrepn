import CombUnipotent.Analysis.SharpLevi

/-! # Bounds on any realization by compact sections containing the two constants -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open SectionTen.InductionStep Principal.Model
variable {A : ClassicalGroup} {s : ℝ}

open QuotientDual
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

structure SphericalModel (A : ClassicalGroup) (s : ℝ)
    (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) where
  i : E →L[ℂ] Sections A
  j : V →L[ℂ] Sections A
  coeff : ∀ g x y, J (π g x) y = dualPairing A (principal A s g (i x)) (j y)
  cont : ∀ x, Continuous fun g ↦ π g x
  one : ∃ x y, i x = 1 ∧ j y = 1

namespace SphericalModel
variable (P : SphericalModel A s π J)

include P in
theorem bounded (hs : s ≤ 1) :
    Bounded A.native.geometry A.sig.kind.mult (order A s) A.native.profile π J := by
  refine ⟨majorant A s ∘ A.native.coord,Frame.supNorm P.i,Frame.supNorm P.j,
    fun _ ↦ mul_pos (exp_pos _) (A.native.hc.pos _),
    (RadialPolynomial.definition_6_5 _ (fun t ↦ (A.native.hc.pos t).le) _).mpr
      ⟨_,majorant_bounded A s,fun _ ↦ le_rfl⟩,
    P.i.continuous.norm,P.j.continuous.norm,fun g x y ↦ ?_⟩
  rw [P.coeff]
  exact principal_majorant A hs g _ _

include P in
theorem witness (hs : 0 ≤ s) :
    ∃ x y, Attains A (order A s) (fun g ↦ J (π g x) y) ∧
      ∀ g, J (π g x) y = (‖J (π g x) y‖ : ℂ) := by
  obtain ⟨x,y,hx,hy⟩ := P.one
  refine ⟨x,y,?_,?_⟩
  · simp only [P.coeff,hx,hy]
    exact spherical_attains A hs
  · intro g
    rw [P.coeff,hx,hy]
    exact spherical_positive A s g

end SphericalModel

def continuousModel (A : ClassicalGroup) (s : ℝ) :
    SphericalModel A s (principal A s) (dualPairing A) :=
  ⟨ContinuousLinearMap.id ℂ _,ContinuousLinearMap.id ℂ _,fun _ _ _ ↦ rfl,
    principal_continuous A s,1,1,rfl,rfl⟩

end BMSZ.Analysis.Sharp
