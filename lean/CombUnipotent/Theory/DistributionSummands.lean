import CombUnipotent.Theory.DistributionData
import CombUnipotent.Theory.PieceOuter

/-! # Ordinary tests and one direct summand give the full restriction comparison -/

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

structure Summands (w : Position C A s z)
    (p : Sheet D (C.Unip xs s z))
    (b : BlockData u e R p.sub M (specialMap w)) where
  t : A.G
  odd : A.det t = -1
  finite : ∀ x : C.Unip xs s z, (T.rep s z x.val).FiniteType
  choice : ∀ x : C.Unip xs s z, ∃ y, p.system.lies x y ∧
    Nonempty (Piece w x.val (b.basis.π (b.view y)))
  mate : ∀ y, Action.Match (pull (outer t) (b.basis.π (b.view y)))
    (b.basis.π (b.view (p.system.conj y)))

def double (b : BlockData u e R p.sub M (specialMap w)) (l : Summands w p b) :
    Branch u e (R := R) p.system.lies M (SpecialGroup A) := by
  apply b.branch p.system.lies LinearMap.id
  intro x
  obtain ⟨y,hy,⟨m⟩⟩ := l.choice x
  exact CharacterSpace.both b.basis b.view b.hx b.closed (b.member _ x.property.irr.1)
    (outer_apply l.t) l.odd (l.finite x) p.system hy m (l.mate y)

end BlockData
end Langlands

end BMSZ.Theory
