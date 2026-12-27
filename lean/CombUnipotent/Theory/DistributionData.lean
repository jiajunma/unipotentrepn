import CombUnipotent.Theory.DistributionFirst

/-! # Build the connected character comparison before reading branching multiplicities -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [LocalAssumptions D] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R V : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace
open Orthogonal
variable {i : G →* T.G s z} {A : Stage} {w : Position C A s z}

/-- The ambient blocks, ordinary standard tests and underlying smooth
categories, before computing the restriction of any irreducible. -/
structure BlockData (u : AmbientInduction D C h z L) (e : EvaluationData q)
    (R V M : Type) [Group M] (i : G →* T.G s z) where
  pure : Pure u.bad e
  right : R ↪ P.R
  view : V ↪ P.S
  p : CharacterSpace.Parabolic M G
  hp : p ∈ D.traceModels M G
  hx : p.target ∈ D.characters G
  basis : p.target.Block P.S
  tests : Tests e p basis
  member : ∀ a ∈ T.cw s z, pull i (T.rep s z a) ∈ p.target.cw
  closed : p.target.ClosedUnderSubobjects

namespace BlockData

variable (b : BlockData u e R V M i)
def read (proj : Module.End ℂ (b.p.target.test →ₗ[ℂ] ℂ)) : Reading T s z b.p.target where
  subgroup := i
  member := b.member
  closed := b.closed
  project := proj

def branch (rel : C.Unip xs s z → V → Prop)
    (proj : Module.End ℂ (b.p.target.test →ₗ[ℂ] ℂ))
    (coeff : ∀ a, Branching b.basis b.view rel a ((b.read proj).trace (T.rep s z a.val))) :
    Branch u e (R := R) rel M G where
  pure := b.pure
  right := b.right
  view := b.view
  p := b.p
  hp := b.hp
  hx := b.hx
  basis := b.basis
  tests := b.tests
  reading := b.read proj
  simple := coeff

/-- The case where no sheet or projection is involved. -/
def plain (b : BlockData u e R (C.Unip xs s z) M i)
    (basis : ∀ a : C.Unip xs s z,
      Action.Match (pull i (T.rep s z a.val)) (b.basis.π (b.view a))) :
    Branch u e (R := R) Eq M G := by
  apply b.branch Eq LinearMap.id
  intro a
  apply atom (y := a)
  · exact trace_match b.hx b.closed (b.member _ a.property.irr.1)
      (b.basis.member _) (basis a)
  exact fun _ ↦ eq_comm

end BlockData
end Langlands

end BMSZ.Theory
