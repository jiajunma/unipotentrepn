import CombUnipotent.Theory.InductionDeck

/-! # Smooth parabolic sections imply both the compact picture and the deck test -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.Symplectic.Two
open Analysis (CompletedTensor pureTensor)
open MeasureTheory Topology

variable {T : Tower} {C : Charts T} {z w : Signs} {S R : Stage}
  {L : A.Linear} {F : GLUnitary.Family L} {x : L.model.U} {i : T.A}

open InducedUnitary

namespace InducedUnitary
variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]

/-- Ordinary normalized sections with prescribed elementary values.
There is no surjectivity requirement on completed tensors. -/
structure ProductSections (X : Action G) (Y : Action H) (Z : Action J) where
  [top : TopologicalSpace J]
  Q : Subgroup J
  K : Subgroup J
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [opens : OpensMeasurableSpace K]
  dk : Measure K
  [finite : IsFiniteMeasureOnCompacts dk]
  [support : dk.IsOpenPosMeasure]
  split : Decomposition Q dk
  sections : Sections split (tensor X Y) Z
  prescribed : ∀ (v : X.V) (w : Y.V), ∃ t, sections.realize t 1 = pureTensor v w

theorem ProductSections.normalized {X : Action G} {Y : Action H} {Z : Action J}
    (P : ProductSections X Y Z) : Normalized X Y Z := by
  let := P.top
  let := P.compact
  let := P.meas
  let := P.opens
  let := P.finite
  let := P.support
  apply P.sections.normalized
  let R := ((ContinuousMap.evalCLM ℂ (1 : J)).comp P.sections.realize).toLinearMap.range
  intro v
  change v ∈ R.topologicalClosure
  refine CompletedTensor.induct (E := X.V) (F := Y.V) (P := fun w ↦ w ∈ R.topologicalClosure)
    v R.isClosed_topologicalClosure ?_ (fun _ _ ↦ R.topologicalClosure.add_mem)
  exact fun a b ↦ R.le_topologicalClosure (P.prescribed a b)

end InducedUnitary

/-- The regular linear factor, or the diagonal quotient in type M.
The source and target groups keep their own fixed coordinates. -/
inductive SectionInduction (C : Charts T) (S : Stage) (z w : Signs)
    (F : GLUnitary.Family L) (x : L.model.U) (y i : T.A) :
    {s : Kind} → Position C S s z → Prop where
  | ordinary {s : Kind} {u : Position C S s z} (hs : s ≠ .M)
      (P : ProductSections (F.rep x) (T.rep s w y) (T.rep s z i)) :
      SectionInduction C S z w F x y i u
  | metaplectic {u : Position C S .M z} (c : S.toClassicalGroup.CoverData)
      {R : Stage} (v : Position C R .M w) (d : R.toClassicalGroup.CoverData)
      (hr : L.quaternionic = false) (hy : C.Belongs R.rows .M w y)
      [TopologicalSpace (T.G .M z)]
      (P : MetaplecticLevi.Model v d F hr x ⟨y,hy⟩ (T.rep .M z i))
      (A : MetaplecticLevi.Above u P) : SectionInduction C S z w F x y i u

variable {s : Kind} {u : Position C S s z} {y : T.A}

theorem SectionInduction.realize (P : SectionInduction C S z w F x y i u) :
    FromLevi s F x (T.rep s w y) (T.rep s z i) ∧ Genuine S.native.defining (u.action i) := by
  cases P with
  | ordinary hs W =>
    exact ⟨by rw [FromLevi,ite_eq_right hs]; exact W.normalized,
      fun he ↦ (hs (u.kind.symm.trans he)).elim⟩
  | metaplectic c v d hr hy W A =>
    exact ⟨by rw [FromLevi,ite_eq_left rfl]; exact ⟨hr,W.normalized⟩,A.genuine c⟩

end BMSZ.Theory
