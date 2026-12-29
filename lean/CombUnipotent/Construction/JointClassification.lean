import CombUnipotent.Construction.PrintedD
import CombUnipotent.Construction.Exhaustion
import CombUnipotent.Continuation.UpperOnly

/-!
# Counting 2.27 and corrected Construction 2.4(b) from one upper bound

Use the same packet in the two papers except in the full orthogonal
case, where restriction has index two. The classical upper bound and
the corrected construction force equality on both sides. No equality
case of the specialization estimate enters the proof.
-/

noncomputable section

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {U O : Type}

/-- U is the packet of Counting and O that of Construction. -/
def Packets (xs : DualPart) (s : Kind) (U O : Type) : Prop :=
  if twists xs s = 1 then Nonempty (O ≃ U) else Nonempty (Clifford O U)

theorem Packets.upper [Finite U] (hp : Packets xs s U O) :
    Nat.card O ≤ twists xs s * Nat.card U := by
  unfold Packets at hp
  split at hp
  · next h =>
      rw [h,one_mul]
      exact (Nat.card_congr hp.some).le
  · next h =>
      have hd : twists xs s = 2 := by unfold twists at *; split <;> simp_all
      rw [hd]
      exact hp.some.upper

/-- This comparison uses the single inequality for the packet of Counting. -/
theorem count_and_exhaust [Finite U] [Finite O] (hg : OrbitInput xs (root s))
    (hp : Packets xs s U O) {f : Labels xs s z → O} (hr : Realized hg z f)
    (hu : Nat.card U ≤ decorations xs s * Nat.card (SpecialAt xs s z)) :
    Function.Bijective f ∧
    Nat.card U = decorations xs s * Nat.card (SpecialAt xs s z) ∧
    Nat.card O = twists xs s * Nat.card U := by
  have lower := Nat.card_le_card_of_injective f hr.injective
  have size : Nat.card (Labels xs s z) =
      twists xs s * (decorations xs s * Nat.card (SpecialAt xs s z)) := by
    rw [card_labels hg,card_special hg]
    rfl
  have hpos : 0 < twists xs s := by unfold twists; split <;> decide
  have hl := size.symm.le.trans (lower.trans hp.upper)
  have he := le_antisymm hu (Nat.le_of_mul_le_mul_left hl hpos)
  rw [← he] at size
  have hall := le_antisymm lower (hp.upper.trans size.symm.le)
  exact ⟨TypeA.complete hr.injective hall,he,hall.symm.trans size⟩

/-- The independent comparison uses the primitive-pair count and the
label map with both possible determinant twists. -/
def jointSpec {xs : DualPart} {s : Kind} {z : Signs} {U O : Type}
    [Finite U] [Finite O] (hg : OrbitInput xs (root s))
    (_ : Packets xs s U O) {f : Labels xs s z → O} (_ : Realized hg z f)
    (_ : Nat.card U ≤ decorations xs s * Nat.card (SpecialAt xs s z)) : Prop :=
  (Function.Injective f ∧ Function.Surjective f) ∧
  Nat.card U = decorations xs s * Nat.card (SpecialAt xs s z) ∧
  Nat.card O = twists xs s * Nat.card U

namespace PrintedD

/-- A finite set mapped with a collision cannot cover the image of an
injection on the same source, even with an arbitrary ambient codomain. -/
theorem missed {I B : Type*} [Finite I] {g f : I → B}
    (hg : ¬ Function.Injective g) (hf : Function.Injective f) :
    ∃ x, ∀ y, g y ≠ f x := by
  by_contra! h
  choose k hk using h
  have hi : Function.Injective k := by
    intro x y he
    apply hf
    rw [← hk x,← hk y,he]
  have hs := Finite.surjective_of_injective hi
  apply hg
  intro x y he
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  rw [hk,hk] at he
  exact congrArg k (hf he)

/-- Once a distinct family is constructed, the printed list necessarily
misses at least one class. No surjectivity of the new list is needed. -/
theorem misses_class {A B : Type*}
    (child : PBP → PPSet → A) (theta : Signs → Signs → A → B)
    (neg det : Signs → ℕ → B → B) {f : Labels [5,1,1,1] .D (5,3) → B}
    (hf : Function.Injective f) :
    ∃ x, ∀ y : Labels [5,1,1,1] .D (5,3), printed child theta neg det y ≠ f x :=
  missed (failure_53 child theta neg det) hf

end PrintedD
end BMSZ.Construction

namespace BMSZ.Counting.Continuation.Catalogue
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source

variable {G H L : Type} [Group G] [Group H] [Finite G] [Finite H] [Fintype L]
  {xs : DualPart} {s : Kind} {i : Branch} {h : DualOrbit xs (root s)}
  {S : Resolution G L} {A : L → Prop} {φ : H →* G} (T : Catalogue S φ h i)
  {C V X B U O W : Type} [Fintype C] [Finite U] [Finite O]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
  {z : Signs} (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)

include D e in
/-- The complete implication from one-sided comparison to both good-parity
statements, conditional on the packet and lift data of Construction. -/
theorem joint_classification (ht : T.testsOn A) (hc : T.cartanBound A (S.mult ρ) z)
    (hg : OrbitInput xs (root s)) (hp : Construction.Packets xs s U O)
    {f : Construction.Labels xs s z → O} (hr : Construction.Realized hg z f) :
    Function.Bijective f ∧
    Nat.card U = decorations xs s * Nat.card (SpecialAt xs s z) ∧
    Nat.card O = Construction.twists xs s * Nat.card U :=
  Construction.count_and_exhaust hg hp hr (T.weak_2_27 D e ht hc hg)

end BMSZ.Counting.Continuation.Catalogue
