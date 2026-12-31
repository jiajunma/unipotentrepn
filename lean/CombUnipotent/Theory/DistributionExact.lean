import CombUnipotent.Theory.DistributionPositive
import CombUnipotent.Theory.FineTheorem

/-! # Exactness and recognition in the block cut out by characters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)

namespace CharacterSpace.Block
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G I : Type} [Group G]
    {A : CharacterSpace G} {X : Action G} (b : A.Block I)
    (ha : A ∈ D.characters G) (hc : A.ClosedUnderSubobjects)

theorem of_simple_trace (ha : A ∈ D.characters G) (hc : A.ClosedUnderSubobjects)
    (hr : GoodCoinvariant.Length A.category X) (hx : X ∈ A.cw)
    (i : I) (h : A.trace X = A.trace (b.π i)) : Nonempty (Action.Match (b.π i) X) := by
  have e : A.trace X = b.expand (Finsupp.single i 1) := by rw [b.single,one_smul,h]
  obtain ⟨w,hw,he⟩ := b.of_expansion ha hc hr hx e
  refine hw.matched ?_
  ext j
  have h := DFunLike.congr_fun he j
  by_cases hh : i = j
  · subst j
    simpa [complexify_apply] using h
  simpa [complexify_apply,hh] using h

/-- Smooth finite length and closure under subobjects and quotients
suffice. Membership of the infinitesimal block is tested solely by
the zero value of the outside multiplicity. -/
def characterChart (ha : A ∈ D.characters G) (hc : A.ClosedUnderSubobjects)
    (hr : A.category.FiniteLength)
    (quot : ∀ {U V W : Action G}, ShortExact U V W → V ∈ A.cw → W ∈ A.cw) :
    b.Chart where
  objects := {Y | Y ∈ A.cw ∧ b.outside ha hc (A.trace Y) = 0}
  cw _ h := h.1
  exact {U V W} e h := by
    have hu := hc e h.1
    have hw := quot e h.1
    obtain ⟨n,hn,_⟩ := b.outside_length ha hc hu (hr U hu)
    obtain ⟨m,hm,_⟩ := b.outside_length ha hc hw (hr W hw)
    have H := h.2
    rw [(hCharacterAdditive.out _ ha).2 _ hu _ h.1 _ hw e,map_add,hn,hm,
      ← Nat.cast_add,Nat.cast_eq_zero,Nat.add_eq_zero_iff] at H
    exact ⟨⟨hu,hn.trans (by simp [H.1])⟩,hw,hm.trans (by simp [H.2])⟩
  label Y h hs := by
    have H := h.2
    rw [b.outside_simple ha hc h.1 hs] at H
    split at H
    · rename_i h'
      obtain ⟨j,hj⟩ := h'
      exact ⟨j,simple_match ha h.1 (b.member j) hs (b.simple j) hj.symm⟩
    exact (one_ne_zero H).elim

theorem object_of_expansion (hr : A.category.FiniteLength)
    (quot : ∀ {U V W : Action G}, ShortExact U V W → V ∈ A.cw → W ∈ A.cw)
    (hx : X ∈ A.cw) {v : I →₀ ℂ} (h : A.trace X = b.expand v) :
    X ∈ (b.characterChart ha hc hr quot).objects :=
  ⟨hx,by rw [h,b.outside_expand]⟩

end CharacterSpace.Block

end BMSZ.Theory
