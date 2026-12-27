import CombUnipotent.Theory.GoodParameterActual

/-! # The zero-dimensional oscillator for the one-row descent -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

open Analysis.Polar.Lie

variable {S A : Stage} {x : ℕ}

/-- The signs of the two classical spaces follow from the dual
group labels of the successor. -/
theorem duality (h : Successor S A x) : S.space.IsHoweDual A.space := by
  constructor
  · rw [S.native.matched.eps,A.native.matched.eps]
    cases he : S.sig.kind <;> simp
      [Analysis.Polar.Lie.sign,Analysis.Polar.Lie.diagonal,h.dual,he,Kind.dual]
  · rw [S.native.matched.d,A.native.matched.d]
    cases he : S.sig.kind <;> simp [grading,h.dual,he,Kind.dual]

def oscillator (G : Type) [Group G] [TopologicalSpace G] : Oscillator G 0 where
  atPoint _ := ⟨ContinuousLinearEquiv.refl ℂ _,MulEquiv.refl _,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  one _ := rfl
  mul _ _ _ := rfl
  strong _ := continuous_const

def frame {V : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V] (C : ClassicalSpace V) :
    Analysis.Symplectic.Adapted C 0 where
  e := LinearEquiv.ofSubsingleton _ _
  real _ := Subsingleton.elim _ _
  quarter _ := Subsingleton.elim _ _
  metric x y := by
    rw [Subsingleton.elim x 0,Subsingleton.elim y 0]
    simp [ClassicalSpace.h]

/-- In this pair the Schrödinger representation acts on functions
of zero variables. The center of the Heisenberg group is unchanged. -/
def pair (h : Successor S A x) (hn : S.sig.dim ≤ 1) :
    DualPair S.native.defining A.native.defining (oscillator (S.G × A.G)) := by
  have : Subsingleton A.V := Module.finrank_zero_iff.mp
    (A.dimension_eq.trans (h.small hn).2.2.2.2)
  refine ⟨duality h,frame (S.space.howeSpace A.space (duality h)),?_⟩
  intro g v t
  exact congrArg (fun p : Phase 0 ↦ point p t)
    (Subsingleton.elim _ _)

end BMSZ.Theory.GoodSingleton
