import CombUnipotent.Analysis.IntegralInducedOrbit
import CombUnipotent.Analysis.IntegralGoodWeak

/-! # The weak-cycle hypotheses in both cases of Lemma 10.6 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS
open ClassicalSpace Isotropic Moment
open scoped Classical

universe u u'

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {hp : Isotropic C P}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {G D K J : Type*} [Group G] [Group K] [Fintype J]
  {A : WeakAC.{u} G} {B : WeakAC.{u'} D}
  {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X] {t : G → X →L[ℂ] X}
  {L : Type*} {Y : L → Type u'} [∀ j, AddCommGroup (Y j)]
  [∀ j, Module ℂ (Y j)] [∀ j, TopologicalSpace (Y j)]
  {r : ∀ j, D → Y j →L[ℂ] Y j}

namespace WavefrontInduction

/-- The family can use the original source or its determinant twist,
including when the projection to the matrix group is a cover. -/
theorem family (π : G →* hp.adapted.space.realGroup) (δ : L → Bool)
    (W : ∀ j, WavefrontInduction hp s.dual (DualPart.momentDescent xs (q.1+q.2)) A B
      (if δ j then byCharacter (determinant π) t else t) (r j))
    (h : Setup s xs q) (hs : RowType C s.dual 0)
    (hq : hp.adapted.space.gradingSignature = q)
    (hd : C.gradingSignature = finalSig s xs q)
    {p : Paths (middle C P) G J} {i : K →* G} {F : Layers (middle C P) X}
    {O : OrbitRanks (middle C P) (DualPart.momentDescent xs (q.1+q.2))}
    (hc : A.Graded p i O) (hf : Layers.Good p i t F) (hl : p.Doubles)
    (hv : A.has t (forget v)) :
    ∀ j, B.has (r j) (InducedWeak s xs q v) := by
  intro j
  apply (W j).induced h hs hq hd
  split
  · exact (hc.determinant hf hl π _).mpr hv
  exact hv

end WavefrontInduction

end BMSZ.Analysis.SectionTen
