import CombUnipotent.Theory.GoodCoinvariantHowe
import CombUnipotent.Theory.GoodTowerAtlas

/-! # Transport of exact sequences from the smooth category -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

open UnitaryLift (ShortExact)

variable {G : Type} [Group G] {U X Y U' X' Y' : Action G}

theorem reverse (i : Action.Match X X') (g : G) (v : X'.V) :
    (equivalence i).symm (X'.act g v) = X.act g ((equivalence i).symm v) := by
  apply (equivalence i).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,intertwines,ContinuousLinearEquiv.apply_symm_apply]

/-- Transfer a given exact sequence, preserving the closed embedding
and the open epimorphism. -/
def exactSequence (e : ShortExact U X Y)
    (i : Action.Match U U') (j : Action.Match X X') (k : Action.Match Y Y') :
    ShortExact U' X' Y' where
  i := (equivalence j).toContinuousLinearMap.comp (e.i.comp
    (equivalence i).symm.toContinuousLinearMap)
  q := (equivalence k).toContinuousLinearMap.comp (e.q.comp
    (equivalence j).symm.toContinuousLinearMap)
  inc g x := by
    change equivalence j (e.i ((equivalence i).symm (U'.act g x))) =
      X'.act g (equivalence j (e.i ((equivalence i).symm x)))
    rw [reverse,e.inc,intertwines]
  proj g x := by
    change equivalence k (e.q ((equivalence j).symm (X'.act g x))) =
      Y'.act g (equivalence k (e.q ((equivalence j).symm x)))
    rw [reverse,e.proj,intertwines]
  closed := (equivalence j).toHomeomorph.isClosedEmbedding.comp
    (e.closed.comp (equivalence i).symm.toHomeomorph.isClosedEmbedding)
  openMap := (equivalence k).isOpenMap.comp (e.openMap.comp (equivalence j).symm.isOpenMap)
  onto := (equivalence k).surjective.comp (e.onto.comp (equivalence j).symm.surjective)
  exactness := by
    ext x
    obtain ⟨z,rfl⟩ := (equivalence j).surjective x
    change equivalence k (e.q ((equivalence j).symm (equivalence j z))) = 0 ↔
      ∃ u, equivalence j (e.i ((equivalence i).symm u)) = equivalence j z
    rw [ContinuousLinearEquiv.symm_apply_apply,map_eq_zero_iff _ (equivalence k).injective]
    change z ∈ e.q.toLinearMap.ker ↔ _
    rw [e.exactness]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨equivalence i u,by rw [ContinuousLinearEquiv.symm_apply_apply]; rfl⟩
    · rintro ⟨u,h⟩
      exact ⟨_,(equivalence j).injective h⟩

variable {α : Type} {P : α → Action G} {I : Set α} (A : Representatives P I)

abbrev category : Category := ⟨G,A.cw⟩

theorem seriesOfMatch (h : Length (category A) X) {x : α}
    (hx : x ∈ I) (i : Action.Match X (P x)) : UnitaryLift.Series P I x := by
  refine Length.rec (C := category A)
    (motive := fun Z _ ↦ ∀ {y : α}, y ∈ I → Action.Match Z (P y) → UnitaryLift.Series P I y)
    ?_ ?_ h hx i
  · intro V hz y _ e
    exact .zero (equivalence e).symm.injective.subsingleton
  · intro U V Y hu _ hy e s _ ih x hx i
    obtain ⟨u,hu,⟨j⟩⟩ := A.complete _ hu
    obtain ⟨y,hy,⟨k⟩⟩ := A.complete _ hy
    exact .step hu hx hy (exactSequence e j i k) (TypeAPacket.matched_simple k s) (ih hu j)

theorem series (h : (category A).FiniteLength) (x : α) (hx : x ∈ I) :
    UnitaryLift.Series P I x :=
  seriesOfMatch A (h _ (A.member x hx)) hx
    (matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl))

end BMSZ.Theory.GoodCoinvariant
