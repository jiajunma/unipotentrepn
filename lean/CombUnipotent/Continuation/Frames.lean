import CombUnipotent.Continuation.Tests

/-! # Testing a full pair and its two possible diagonal labels -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {xs : DualPart} {s : Kind} {i : Branch} {p q : Pair}

abbrev Ranked (c : Component) (p : Pair) := p.1.card + p.2.card = c.S.rank

def whole (c : Component) (p : Pair) (hp : Ranked c p) : Test where
  K := c.subgroup
  W := SignedPerm c.I
  φ := c.subgroup.subtype
  rep := FDRep.of (Wreath.label (c.S.chart hp) (part p.1) (part p.2))

theorem whole_mult (c : Component) (p : Pair) (hp : Ranked c p) :
    (whole c p hp).mult = c.direct p := by
  rw [Component.direct,dite_eq_left hp]
  rfl

open Diagonal Paired

def halfTest (P : YoungDiagram) {x : Letters P.card → ℤ}
    (hx : ∀ a, x a ≠ 0) (b : Branch) : Test where
  K := _
  W := _
  φ := toEven hx
  rep := FDRep.of (chosen (part P) b)

def Split (c : Component) (p : Pair) :=
  c.b.full = false ∧ p.1 = p.2 ∧ p.1.card ≠ 0

theorem tag_change (c : Component) (p : Pair) (i j : Branch) :
    tag c.b.full i p = tag c.b.full j p ↔ (Split c p → i = j) := by
  cases hf : c.b.full
  · simp only [tag,orientation,Split,hf,ite_false,Bool.false_eq_true,
      Label.even.injEq,true_and]
    split
    · next h => exact ⟨fun he _ ↦ Option.some.inj he,fun he ↦ congrArg some (he h)⟩
    · next h => exact iff_of_true rfl (fun hh ↦ (h hh).elim)
  · simp [tag,Split,hf]

/-- The ordinary test outside a nonempty split diagonal. On a split
diagonal use a signed realization of the neutral element and the chosen
irreducible. The allowed number of negative entries is part of the chart. -/
inductive Frame (c : Component) (δ : YoungDiagram) (allowed : ℕ → Prop)
    (p : Pair) (b : Branch) : Test → Prop where
  | ordinary (hp : Ranked c p) (hn : ¬ Split c p) :
      Frame c δ allowed p b (whole c p hp)
  | diagonal (hs : Split c p) (x : Letters p.1.card → ℤ) (hx : ∀ a, x a ≠ 0)
      (ht : IsSpectrum 0 x δ) (ha : allowed (negatives x)) :
      Frame c δ allowed p b (halfTest p.1 hx b)

theorem obtain_frame (c : Component) (δ : YoungDiagram) (allowed : ℕ → Prop)
    (p : Pair) (i b : Branch) (hp : Ranked c p) (hc : c.truncated p = 1)
    (hs : Split c p → ∃ n, allowed n ∧ SplitAt c δ p.1 n i) :
    ∃ T, Frame c δ allowed p b T ∧
      T.mult = if tag c.b.full b p = tag c.b.full i p then 1 else 0 := by
  rw [Component.truncated] at hc
  split at hc
  · next ht =>
    simp only [tag_change]
    by_cases hd : Split c p
    · obtain ⟨n,hn,x,hx,hδ,he,hm⟩ := hs hd
      refine ⟨_,.diagonal hd x hx hδ (he.symm ▸ hn),?_⟩
      have ht' : c.test (p.1,p.1) := (show (p.1,p.1) = p from Prod.ext rfl hd.2.1) ▸ ht
      have hh := hm b
      simpa only [ite_eq_left ht',hd.2.2,false_or,hd,true_implies] using! hh
    · exact ⟨_,.ordinary hp hd,by simp [whole_mult,hc,hd]⟩
  · contradiction

end BMSZ.Counting.Continuation
