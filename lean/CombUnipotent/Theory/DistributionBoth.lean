import CombUnipotent.Theory.DistributionBranching
import CombUnipotent.Theory.SectionPfaffian

/-! # Compute an entire restriction character from one special summand -/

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
variable {D : LocalData}
    [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {T : Tower} {C : Charts T}
    {xs : DualPart} {s : Kind} {z : Signs} {A : Stage} {w : Position C A s z}
    {X : CharacterSpace (SpecialGroup A)} {I V : Type}
    {σ : SpecialGroup A →* SpecialGroup A} {t : A.G}
    (b : X.Block I) (v : V ↪ I) (hx : X ∈ D.characters (SpecialGroup A))
    (hc : X.ClosedUnderSubobjects) {x : C.Unip xs s z}
    (mem : pull (specialMap w) (T.rep s z x.val) ∈ X.cw)
    (h : ∀ g, (σ g).val = t * g.val * t⁻¹) (odd : A.det t = -1)
    (k : (T.rep s z x.val).FiniteType)
include mem h odd k hx hc

theorem both (c : Clifford (C.Unip xs s z) V) {y : V} (hy : c.lies x y)
    (p : Piece w x.val (b.π (v y)))
    (m : Action.Match (pull σ (b.π (v y))) (b.π (v (c.conj y)))) :
    Branching b v c.lies x (X.trace (pull (specialMap w) (T.rep s z x.val))) := by
  by_cases he : c.conj y = y
  · rw [he] at m
    have ht := p.total h odd x.property.irr k m.symm
    exact atom _ _ _ _ _ (trace_match hx hc mem (b.member _) (p.whole ht))
      (fun z ↦ by rw [c.restriction hy,he,or_self])
  have hm : ¬ Nonempty (Action.Match (b.π (v y)) (pull σ (b.π (v y)))) := by
    rintro ⟨e⟩
    exact he (v.injective (b.separate _ _ (GoodTower.equivalence (e.trans m))
      (e.trans m).intertwines)).symm
  obtain ⟨u⟩ := p.split h odd x.property.irr k hm
  apply pair _ _ _ _ _ _ (c.restriction hy) he
  rw [(hCharacterAdditive.out X hx).2 _ (hc u mem) _ mem _ (b.member _) u,
    trace_match hx hc (hc u mem) (b.member _) m]

end CharacterSpace

end BMSZ.Theory
