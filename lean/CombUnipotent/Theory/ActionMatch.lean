import CombUnipotent.Theory.FiniteTypeSchur

/-! # Compose and invert equivariant topological identifications -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Action.Match
variable {G : Type} [Group G] {X Y Z : Action G}

def refl (X : Action G) : X.Match X :=
  GoodTower.matchOfEquiv (ContinuousLinearEquiv.refl ℂ X.V) (fun _ _ ↦ rfl)

def trans (e : X.Match Y) (d : Y.Match Z) : X.Match Z where
  f := d.f.comp e.f
  top := d.top.comp e.top
  onto := d.onto.comp e.onto
  intertwines g x := by
    exact (congrArg d.f (e.intertwines g x)).trans (d.intertwines _ _)

def symm (e : X.Match Y) : Y.Match X := by
  let i := GoodTower.equivalence e
  refine GoodTower.matchOfEquiv i.symm ?_
  intro g v
  apply i.injective
  have h : i (X.act g (i.symm v)) = Y.act g (i (i.symm v)) := e.intertwines _ _
  rw [h,i.apply_symm_apply,i.apply_symm_apply]

end Action.Match

end BMSZ.Theory
