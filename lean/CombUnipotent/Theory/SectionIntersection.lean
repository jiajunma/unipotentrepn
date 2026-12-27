import CombUnipotent.Theory.SectionKernel

/-! # Pass from a residual intertwiner to the restricted parabolic model -/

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
variable {N : Type} [Group N] {B : Action N} [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
    {D : Set (ℝ → H)} {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K} {A : Decomposition Q dk}
    {X : Action M} {Y : Action G} {S : Sections A (tensor B X) Y}
    {K' : Subgroup H} [MeasurableSpace K'] {dk' : Measure K'}
    {A' : Decomposition (Q.comap i) dk'} {X' : Action L} {Y' : Action H}
    {S' : Sections A' (tensor B X') Y'}

/-- Equality of the two square roots and the two Levi projections
on Q intersected with the determinant kernel. -/
structure Intersection (S : Sections A (tensor B X) Y)
    (S' : Sections A' (tensor B X') Y') (j : L →* M) : Prop where
  modulus : ∀ b, A'.δ b = A.δ (toQ Q i b)
  linear : ∀ b, (S'.levi b).1 = (S.levi (toQ Q i b)).1
  smaller : ∀ b, j (S'.levi b).2 = (S.levi (toQ Q i b)).2

namespace Intersection
variable {j : L →* M}

def fibre (h : Intersection S S' j) (c : Action.Match (Langlands.pull j X) X') :
    Fibre S S' where
  e := onSecond B (X := X) (W := X') (GoodTower.equivalence c)
  commute b v := by
    let e : X.V ≃L[ℂ] X'.V := GoodTower.equivalence c
    change onSecond B e ((Real.sqrt (A.δ _) : ℂ) • (tensor B X).act (S.levi _) v) =
      (Real.sqrt (A'.δ _) : ℂ) • (tensor B X').act (S'.levi b) (onSecond B e v)
    rw [map_smul,h.modulus]
    congr 1
    have hc (x : X.V) : e ((1 : ℂ) • X.act (S.levi (toQ Q i b)).2 x) =
        X'.act (S'.levi b).2 (e x) := by
      rw [one_smul,← h.smaller]
      exact c.intertwines _ x
    have hw := onSecond_action B e (S'.levi b).1 _ _ _ hc v
    rw [one_smul,h.linear] at hw
    rw [← Prod.eta (S'.levi b),h.linear]
    exact hw

theorem equivalence [IsTopologicalGroup G] (h : Intersection S S' j)
    (c : Action.Match (Langlands.pull j X) X') (m : Full S Z) (n : Full S' D)
    (p : Directions i D Z) (cover : Covers Q i)
    (eval : ∀ (b : B.V) (x : X.V), ∃ y, S.realize y 1 = Analysis.pureTensor b x) :
    Nonempty (Action.Match (Langlands.pull i Y) Y') :=
  (h.fibre c).equivalence m n p cover (dense_product eval)

end Intersection
end SmoothInduction

end BMSZ.Theory
