import CombUnipotent.Theory.DistributionBoth

/-! # Project a single irreducible restriction to the chosen orientation -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open Orthogonal
namespace CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {T : Tower} {C : Charts T}
    {xs : DualPart} {s : Kind} {z : Signs} {A : Stage} {w : Position C A s z}
    {X : CharacterSpace (SpecialGroup A)} {I V : Type}
    {σ : SpecialGroup A →* SpecialGroup A} {t : A.G}
    (b : X.Block I) (hx : X ∈ D.characters (SpecialGroup A))
    (hc : X.ClosedUnderSubobjects) {x : C.Unip xs s z}
    (mem : pull (specialMap w) (T.rep s z x.val) ∈ X.cw)
    (h : ∀ g, (σ g).val = t * g.val * t⁻¹) (odd : A.det t = -1)
    (k : (T.rep s z x.val).FiniteType)
include mem h odd k hx hc

theorem first (c : Clifford (C.Unip xs s z) V) (o : c.Oriented)
    (v : {y // o.first y} ↪ I) (dis : b.DisjointPull σ) (onto : Function.Surjective σ)
    {y : {y // o.first y}} (hy : c.lies x y.val)
    (p : Piece w x.val (b.π (v y))) :
    Branching b v (fun a t ↦ c.lies a t.val) x
      (projector b hx hc (X.trace (pull (specialMap w) (T.rep s z x.val)))) := by
  obtain ⟨u⟩ := p.split h odd x.property.irr k (dis (v y) (v y))
  refine atom _ _ _ _ _ (y := y) ?_ ?_
  · rw [(hCharacterAdditive.out X hx).2 _ (hc u mem) _ mem _ (b.member _) u,
      map_add,projector_zero hx hc b (hc u mem) (simplePull σ onto (b.simple (v y)))
        (fun i ↦ dis i (v y)),projector_fixed,zero_add]
  · intro z
    exact ⟨fun hz ↦ Subtype.ext (o.unique_first hz hy z.property y.property),
      fun e ↦ e.symm ▸ hy⟩

end CharacterSpace

end BMSZ.Theory
