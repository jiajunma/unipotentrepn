import CombUnipotent.Theory.SectionIntersection
import CombUnipotent.Theory.SectionPiece
import CombUnipotent.Theory.SectionReflection

/-! # The nontrivial residual orthogonal restriction in JAMS Section 12.1 -/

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

variable {N : Type} [Group N] {i : H →* G} {j : L →* M}
    {B : Action N} {X : Action M} {X' : Action L}
    {Y : Action G} {Y' : Action H} {δ : G →* ℂ} {χ : M →* ℂ}

/-- The full and connected inductions in compatible group coordinates.
All conditions on the intersection are fibre conditions. -/
structure Restricted (i : H →* G) (j : L →* M) (B : Action N) (X : Action M) (X' : Action L)
    (Y : Action G) (Y' : Action H) (δ : G →* ℂ) (χ : M →* ℂ) where
  [gTop : TopologicalSpace G]
  [group : IsTopologicalGroup G]
  [hTop : TopologicalSpace H]
  kernel : Kernel i δ
  Q : Subgroup G
  K : Subgroup G
  [meas : MeasurableSpace K]
  dk : Measure K
  A : Decomposition Q dk
  S : Sections A (tensor B X) Y
  orig : Full S (lines G)
  eval : ∀ (b : B.V) (x : X.V), ∃ y, S.realize y 1 = Analysis.pureTensor b x
  flag : FlagAction Q (fun q ↦ (S.levi q).2) δ χ
  onto : Function.Surjective (fun q ↦ (S.levi q).2)
  K' : Subgroup H
  [meas' : MeasurableSpace K']
  dk' : Measure K'
  A' : Decomposition (Q.comap i) dk'
  S' : Sections A' (tensor B X') Y'
  sub : Full S' (lines H)
  compatibility : Intersection S S' j

theorem Restricted.intertwiner (R : Restricted i j B X X' Y Y' δ χ)
    (hn : ∃ m, χ m = -1) (c : Action.Match (Langlands.pull j X) X') :
    Nonempty (Action.Match (Langlands.pull i Y) Y') := by
  let := R.gTop
  let := R.group
  let := R.hTop
  let := R.meas
  let := R.meas'
  exact R.compatibility.equivalence c R.orig R.sub R.kernel.directions
    (R.kernel.covers_of_residual R.flag R.onto hn) R.eval

open Orthogonal

theorem from_piece {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}
    {u : Position C S s z} {a b : T.A} {V : Action (SpecialGroup S)}
    {χ : T.G s z →* ℂ} (d : ∀ g, χ (u.group g) = S.det g)
    (ht : twists S.rows s = 2) (ha : T.Irr s z a) (h : Separated u a b)
    (p : Piece u a V) (m : CharacterIso (T.rep s z a) (T.rep s z b) χ)
    (R : Restricted i (specialMap u) B (T.rep s z a) V Y Y' δ χ) :
    Nonempty (Action.Match (Langlands.pull i Y) Y') :=
  R.intertwiner (smaller_reflection u χ d ht) (p.matchOfPartner ha h d m)

end SmoothInduction

end BMSZ.Theory
