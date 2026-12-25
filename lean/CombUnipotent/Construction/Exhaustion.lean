import CombUnipotent.Construction.Ordinary
import CombUnipotent.Construction.OrthogonalInduction
import CombUnipotent.CountingProof.PieriBranching

/-!
# The counting inequality and exhaustion in Theorems 5.2 and 3.16(b)

The packet for a full orthogonal group need not initially have the
largest possible size. Its cardinality is determined by the proof.
-/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting Quaternionic

variable {xs : DualPart} {s : Kind} {z : Signs} {U S : Type*}

/-- The part of the count supplied by the connected group. -/
def Multiplicity (S : Type*) (xs : DualPart) (s : Kind) (z : Signs) : Prop :=
  Nat.card S = Nat.card (Pieri.Good xs s z)

theorem Multiplicity.card (h : OrbitInput xs (root s)) (hc : Multiplicity S xs s z) :
    Nat.card S = goodCount xs s z :=
  hc.trans ((Nat.card_congr (Pieri.goodEquiv h z)).symm.trans (card_family h z))

/-- The two cases of Proposition 3.6. Only the SO multiplicity is
needed in the second case. -/
def UpperInput (U : Type*) (xs : DualPart) (s : Kind) (z : Signs) : Prop :=
  if twists xs s = 1 then Multiplicity U xs s z else
    ∃ S : Type, Finite S ∧ Nonempty (Clifford U S) ∧ Multiplicity S xs s z

theorem prop_3_6 (h : OrbitInput xs (root s)) (hi : UpperInput U xs s z) :
    Nat.card U ≤ Nat.card (Labels xs s z) := by
  rw [card_labels h]
  unfold UpperInput at hi
  split at hi
  · next h₁ => rw [hi.card h,h₁,one_mul]
  · next h₂ =>
    have he : twists xs s = 2 := by unfold twists at *; split <;> simp_all
    obtain ⟨S,hf,⟨c⟩,hc⟩ := hi
    rw [he,← hc.card h]
    exact c.upper

/-- With quaternionic forms the associated cycle itself is injective.
Zero twists and the empty selection disappear under this equivalence. -/
noncomputable def starEquiv (h : OrbitInput xs (root s)) (hq : quaternionic s) (z : Signs) :
    Labels xs s z ≃ ↥(Fibre s (bvCols xs (root s)) z) := by
  have ht : twists xs s = 1 := by cases s <;> first | contradiction | rfl
  let e : Labels xs s z ≃ FamilyAt xs s z :=
    (show Labels xs s z ≃ ExtendedAt xs s z by
      unfold Labels; rw [ht]; exact Equiv.prodUnique _ _).trans (extendedEquiv h z).symm
  refine e.trans ?_
  cases s with
  | Cstar => exact Equiv.ofBijective _ ((fixed_C h).prop_4_11 z).bijective
  | Dstar => exact Equiv.ofBijective _ ((fixed_D h).prop_4_11 z).bijective
  | B | C | D | M => contradiction

/-- The lift and associated-cycle inputs of Theorem 5.1, in a packet
of isomorphism classes. For ordinary groups A is the ambient set of all
isomorphism classes on the tower of groups. For quaternionic groups it
suffices to specify the unmarked associated cycle on U. -/
def Realized (h : OrbitInput xs (root s)) (z : Signs) (f : Labels xs s z → U) : Prop :=
  (∃ (hr : quaternionic s = false) (A : Type) (m : Howe A) (incl : U → A),
    ∀ t, incl (f t) = m.ordinaryMap h hr z t) ∨
  (∃ (hq : quaternionic s) (ac : U → SYD.Cycle),
    ∀ t, ac (f t) = (starEquiv h hq z t).val)

theorem Realized.injective {h : OrbitInput xs (root s)} {f : Labels xs s z → U}
    (hr : Realized h z f) : Function.Injective f := by
  intro x y he
  rcases hr with ⟨hs,A,m,i,hm⟩|⟨hs,ac,hm⟩
  · apply m.ordinary_injective h hs z
    rw [← hm,← hm,he]
  · apply (starEquiv h hs z).injective
    exact Subtype.ext (by rw [← hm,← hm,he])

/-- Exhaustion, with no equality assumption for the full O packet. -/
theorem thm_5_2 [Finite U] (h : OrbitInput xs (root s)) {f : Labels xs s z → U}
    (hi : UpperInput U xs s z) (hr : Realized h z f) : Function.Bijective f := by
  exact TypeA.complete hr.injective (le_antisymm
    (Nat.card_le_card_of_injective f hr.injective) (prop_3_6 h hi))

theorem thm_3_16_b [Finite U] (h : OrbitInput xs (root s)) {f : Labels xs s z → U}
    (hi : UpperInput U xs s z) (hr : Realized h z f) :
    Function.Bijective f ∧ Nat.card U = twists xs s * goodCount xs s z := by
  have hb := thm_5_2 h hi hr
  exact ⟨hb,(Nat.card_eq_of_bijective f hb).symm.trans (card_labels h z)⟩

/-- Theorem 5.3(b) for C* and D*, from the same data. -/
theorem thm_5_3_star [Finite U] (h : OrbitInput xs (root s)) (hq : quaternionic s)
    (hi : UpperInput U xs s z) (f : Labels xs s z → U) (ac : U → SYD.Cycle)
    (hc : ∀ t, ac (f t) = (starEquiv h hq z t).val) :
    Function.Injective ac ∧ Set.range ac = Fibre s (bvCols xs (root s)) z := by
  have hb := thm_5_2 h hi (f := f) (Or.inr ⟨hq,ac,hc⟩)
  constructor
  · intro u v he
    obtain ⟨x,rfl⟩ := hb.2 u
    obtain ⟨y,rfl⟩ := hb.2 v
    rw [hc,hc] at he
    exact congrArg f ((starEquiv h hq z).injective (Subtype.ext he))
  · ext L
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := hb.2 u
      rw [hc]; exact (starEquiv h hq z x).property
    · intro hL
      obtain ⟨x,hx⟩ := (starEquiv h hq z).surjective ⟨L,hL⟩
      exact ⟨f x,by rw [hc,hx]⟩

end BMSZ.Construction
