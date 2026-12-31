import CombUnipotent.Theory.DistributionSummands

/-! # Oriented comparison on individual irreducibles from the chosen summand and central character -/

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
variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R V : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace
open Orthogonal
variable {i : G →* T.G s z} {A : Stage} {w : Position C A s z}

namespace BlockData

/-- One actual summand in the selected infinitesimal block for
each full action. The opposite summand is obtained by translation. -/
structure Selected (w : Position C A s z) (p : Sheet D (C.Unip xs s z))
    (a : p.system.Oriented)
    (b : BlockData u e R {y // a.first y} M (specialMap w)) where
  t : A.G
  odd : A.det t = -1
  finite : ∀ x : C.Unip xs s z, (T.rep s z x.val).FiniteType
  choice : ∀ x : C.Unip xs s z, ∃ y : {y // a.first y}, p.system.lies x y.val ∧
    Nonempty (Piece w x.val (b.basis.π (b.view y)))
  rows : A.rows = xs
  F : Central.Parameters D A
  action : F.Action
  line : ∀ i x y, A.dirs.curve i (x+y) = A.dirs.curve i x * A.dirs.curve i y
  central : PfaffianBlock F (SpecialGroup A).subtype b.basis

variable (b : BlockData u e R {y // a.first y} M (specialMap w)) (l : Selected w p a b)
omit hCharacterIndependent hCharacterAdditive in
include l in
theorem Selected.lift (i : A.dirs.generators) :
    ∃ f : ℝ → SpecialGroup A, ∀ x, (f x).val = A.dirs.curve i x := by
  have h (x : ℝ) : A.det (A.dirs.curve i x) = 1 := by
    rw [← add_halves x,l.line,Orthogonal.mul,FinalTwist.square]
  exact ⟨fun x ↦ ⟨_,h x⟩,fun _ ↦ rfl⟩

omit hCharacterIndependent hCharacterAdditive in
theorem Selected.disjoint (ht : TwoOrbits xs s) : b.basis.DisjointPull (outer l.t) :=
  l.central.separate l.action (OrientedSections.nonzero w l.rows l.F ht)
    l.odd (l.lift b) (outer_apply l.t)

def selected (ht : TwoOrbits xs s) : Branch u e (R := R)
    (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val) M (SpecialGroup A) := by
  apply b.branch _ (projector b.basis b.hx b.closed)
  intro x
  obtain ⟨y,hy,⟨m⟩⟩ := l.choice x
  exact CharacterSpace.first b.basis b.hx b.closed (b.member _ x.property.irr.1)
    (outer_apply l.t) l.odd (l.finite x) p.system a b.view
    (l.disjoint b ht) (outer_onto _) hy m

end BlockData
end Langlands

end BMSZ.Theory
