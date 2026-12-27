import CombUnipotent.Theory.OrthogonalFiber

/-! # Saturation of a constituent count without assuming coverage -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate


namespace Orthogonal

variable {X Y : Type} (π : X → Y)

/-- A fiber cannot be a singleton when every fiber has size at most
two and the total size attains twice the base size. This argument does
not require a surjectivity hypothesis. -/
theorem partner [Finite Y] (hc : Nat.card X = 2 * Nat.card Y)
    (ht : ∀ a b c, π a = π b → π b = π c → a ≠ b → b ≠ c → a = c)
    (x : X) : ∃ w, π w = π x ∧ w ≠ x := by
  let p (y : Y) := if h : ∃ a, π a = y then h.choose else x
  have hp (a : X) : π (p (π a)) = π a := by
    have he : ∃ c, π c = π a := ⟨a,rfl⟩
    dsimp only [p]
    rw [dite_eq_left he]
    exact he.choose_spec
  let label (a : X) := decide (a = p (π a))
  let f (a : X) := (π a,label a)
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨he,hb⟩ := Prod.mk.inj h
    simp only [label,he,decide_eq_decide] at hb
    by_cases ha : a = p (π b)
    · exact ha.trans ((hb.mp ha).symm)
    · exact ht a (p (π b)) b (he.trans (hp b).symm) (hp b) ha (Ne.symm (mt hb.mpr ha))
  have hs : Function.Surjective f := by
    have : Finite X := Finite.of_injective f hi
    exact ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,by
      rw [hc,Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],mul_comm]⟩).2
  obtain ⟨w,hw⟩ := hs (π x,!(label x))
  obtain ⟨he,hb⟩ := Prod.mk.inj hw
  refine ⟨w,he,?_⟩
  intro heq
  subst w
  cases h : label x <;> simp [h] at hb

end Orthogonal

end BMSZ.Theory
