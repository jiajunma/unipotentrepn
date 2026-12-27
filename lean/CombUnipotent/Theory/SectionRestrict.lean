import CombUnipotent.Theory.SectionExtend

/-! # Restriction of normalized induction to an open subgroup meeting all parabolic cosets -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
variable [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
    {D : Set (ℝ → H)} {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K} {A : Decomposition Q dk}
    {X : Action M} {Y : Action G} {S : Sections A X Y}
    {K' : Subgroup H} [MeasurableSpace K'] {dk' : Measure K'}
    {A' : Decomposition (Q.comap i) dk'} {X' : Action L} {Y' : Action H}
    {S' : Sections A' X' Y'}

/-- Identification of the normalized fibres over the intersection. -/
structure Fibre (S : Sections A X Y) (S' : Sections A' X' Y') where
  e : X.V ≃L[ℂ] X'.V
  commute : ∀ b x, e (weight S (toQ Q i b) x) = weight S' b (e x)

namespace Fibre
variable (c : Fibre S S')

def family (x : H) : Y.V →L[ℂ] X'.V :=
  c.e.toContinuousLinearMap.comp (value S (i x))

theorem restrict (m : Full S Z) (n : Full S' D) (p : Directions i D Z) :
    ∃ T : Y.V →L[ℂ] Y'.V, ∀ y x, S'.realize (T y) x = c.e (S.realize y (i x)) := by
  apply n.lift m.complete c.family
  · exact fun v ↦ ((m.smooth v).pull i p.cont p.map).comp c.e.toContinuousLinearMap
  intro y b x
  change c.e (S.realize y (i (b.val * x))) = weight S' b (c.e (S.realize y (i x)))
  rw [map_mul,← c.commute,← covariance]
  rfl

theorem back (y : Y'.V) : OnSubgroup S i (fun x ↦ c.e.symm (S'.realize y x)) := by
  intro b x
  apply c.e.injective
  rw [c.e.apply_symm_apply,c.commute,c.e.apply_symm_apply,covariance]

include c in
theorem equivalence [IsTopologicalGroup G] (m : Full S Z) (n : Full S' D)
    (p : Directions i D Z) (cover : Covers Q i) (dense : DenseRange (value S 1)) :
    Nonempty (Action.Match (Langlands.pull i Y) Y') := by
  obtain ⟨T,hT⟩ := c.restrict m n p
  refine matched (V := Langlands.pull i Y) ⟨m.complete.count,m.complete.complete⟩
    n.complete T ?_ ?_ ?_
  · intro g y
    change Y.V at y
    change T (Y.act (i g) y) = Y'.act g (T y)
    apply same S'
    intro x
    rw [hT,S.translate,S'.translate,hT,map_mul i]
  · change Function.Injective (T : Y.V → Y'.V)
    intro x y hxy
    apply same S
    intro g
    obtain ⟨q,a,rfl⟩ := cover g
    rw [covariance,covariance]
    apply congrArg (weight S q)
    apply c.e.injective
    rw [← hT,← hT,hxy]
  · change Function.Surjective (T : Y.V → Y'.V)
    intro y
    obtain ⟨x,hx⟩ := (c.back y).extend dense m p cover
      ((n.smooth y).comp c.e.symm.toContinuousLinearMap)
    refine ⟨x,same S' (fun a ↦ ?_)⟩
    rw [hT,hx,c.e.apply_symm_apply]

end Fibre
end SmoothInduction

end BMSZ.Theory
