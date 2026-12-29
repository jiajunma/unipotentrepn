import CombUnipotent.Continuation.IntegralWall

/-!
# The special label at a singular character

In the notation of IntegralCells, P.j means tensoring by the sign
character. In particular P.j i, for i a Leading label, is the
*untwisted* little-j constituent. The b-value records first occurrence
in the symmetric algebra. The a-value is Lusztig's, as in Geck.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.IntegralCells
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
  [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
  {P : IntegralCells S φ Ω}

/-- Lusztig's unique special representation per family and the
a-value inequality for constituents of parabolic sign induction. -/
structure SpecialLabels (P : IntegralCells S φ Ω) where
  sp : Ω → L
  b : L → ℕ
  family : ∀ c, P.cell (sp c) = c
  criterion : ∀ i, sp (P.cell i) = i ↔ P.a (P.cell i) = b i
  bound : ∀ i, P.a (P.cell i) ≤ b i
  lower : ∀ i, inducedMultiplicity φ (P.χ.comp φ) (S.action i) ≠ 0 →
    P.n ≤ P.a (P.cell i)

namespace SpecialLabels
variable (R : SpecialLabels P)

/-- The two conclusions of the parabolic discriminant argument.
No hypothesis is made about specialness after twisting. -/
def Leading (i : L) : Prop :=
  inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) = 1 ∧ R.b (P.j i) = P.n

omit [Finite H] in
theorem injective : Function.Injective R.sp :=
  Function.LeftInverse.injective R.family

variable {R} {i : L}

theorem Leading.one (h : R.Leading i) : weight S φ i = 1 := by
  rw [← sign_restriction P.χ P.j P.act]
  exact h.1

omit [Finite H] in
theorem Leading.degree (h : R.Leading i) : P.a (P.cell (P.j i)) = P.n :=
  le_antisymm ((R.bound _).trans_eq h.2) (R.lower _ (by rw [h.1]; exact one_ne_zero))

theorem Leading.retained (h : R.Leading i) : i ∈ P.support :=
  (P.mem_support _).mpr ⟨by rw [h.one]; exact one_ne_zero,h.degree⟩

omit [Finite H] in
theorem Leading.before (h : R.Leading i) : R.sp (P.cell (P.j i)) = P.j i :=
  (R.criterion _).mpr (h.degree.trans h.2.symm)

/-- A left cell decomposition of ordinary induction of the trivial
character. Each cell and its sign twist contain their respective
special member with multiplicity one (Geck, Remark 2.3, proof of
Lemma 3.2 and Theorem 4.7). -/
structure InducedCells (R : SpecialLabels P) (C : Type) [Fintype C] where
  part : C → L → ℕ
  which : C → Ω
  split : ∀ k, weight S φ k = ∑ c, part c k
  outside : ∀ c k, P.cell k ≠ which c → part c k = 0
  once : ∀ c, part c (R.sp (which c)) = 1
  twisted : ∀ c k, P.cell k = which c → R.sp (P.cell (P.j k)) = P.j k → part c k = 1

variable {C : Type} [Fintype C] (J : R.InducedCells C)

omit [Finite H] in
theorem InducedCells.same_parts (h : R.Leading i) (c : C) :
    J.part c (R.sp (P.cell i)) = J.part c i := by
  by_cases hf : P.cell i = J.which c
  · rw [J.twisted c i hf h.before,hf,J.once]
  rw [J.outside _ _ hf,J.outside _ _ (by rwa [R.family])]

include J in
theorem InducedCells.special_once (h : R.Leading i) :
    weight S φ (R.sp (P.cell i)) = 1 := by
  rw [← h.one,J.split,J.split]
  exact sum_congr rfl fun c _ ↦ J.same_parts h c

include J in
/-- The special member belongs to the support even when it differs
from the post-twist leading label. -/
theorem InducedCells.unique_special (h : R.Leading i) (k : L) :
    (k ∈ P.support ∧ P.a (P.cell k) = R.b k) ↔ k = R.sp (P.cell i) := by
  constructor
  · rintro ⟨hk,hb⟩
    rw [← (R.criterion _).mpr hb,P.same_cell hk,P.same_cell h.retained]
  · rintro rfl
    constructor
    · apply (P.active_iff _).mpr
      exact ⟨((R.family _).trans (P.same_cell h.retained)).le,
        by rw [J.special_once h]; exact one_ne_zero⟩
    · exact (R.criterion _).mp (by rw [R.family])

end SpecialLabels

namespace HighestWall.Primitive
variable {D : P.HighestWall} {Z : Type} [PartialOrder Z] (I : D.Primitive Z)
  {R : SpecialLabels P} {i : L}

/-- The support statement without comparing the two partial orders. -/
def activeSpec {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
    {P : IntegralCells S φ Ω} {D : P.HighestWall}
    {Z : Type} [PartialOrder Z] (I : D.Primitive Z) (A : L → Prop)
    (_ : ∀ k, A k → I.dim (P.cell k) ≤ I.dim (I.attach I.top))
    (_ : ∀ k, P.cell k = I.attach I.top → A k) (k : L) : Prop :=
  k ∈ P.support ↔ A k ∧ inducedMultiplicity φ 1 (S.action k) ≠ 0

/-- Test the maximal ideal against the special representative, with
the two lowest-degree inputs written out. -/
def maximalIffSpec {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
    {P : IntegralCells S φ Ω} {D : P.HighestWall}
    {Z : Type} [PartialOrder Z] (I : D.Primitive Z)
    {R : SpecialLabels P} {i : L}
    (_ : inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) = 1 ∧ R.b (P.j i) = P.n)
    (u : D.simples) : Prop :=
  I.ann u = I.top ↔ R.sp (I.attach (I.ann u)) = R.sp (P.cell i)

/-- Membership in the cutoff only needs to bound the dimension.
This also works when the integral Weyl group is smaller than the
ambient group and no comparison of the two closure orders is given. -/
theorem active_family {k : L} (hd : I.dim (P.cell k) ≤ I.dim (I.attach I.top))
    (hw : weight S φ k ≠ 0) : P.cell k = I.attach I.top := by
  obtain ⟨⟨u,hu⟩⟩ := (D.survives_iff (P.cell k)).mpr ⟨k,rfl,hw⟩
  have he := (I.compare u).trans hu
  rcases (I.contains u).eq_or_lt with h|h
  · exact he.symm.trans (congrArg I.attach h)
  · rw [← he] at hd
    exact ((I.strict u h).not_ge hd).elim

theorem active_support (A : L → Prop)
    (hc : ∀ k, A k → I.dim (P.cell k) ≤ I.dim (I.attach I.top))
    (hf : ∀ k, P.cell k = I.attach I.top → A k) (k : L) :
    k ∈ P.support ↔ Active S A φ k := by
  constructor
  · intro hk
    exact ⟨hf _ ((P.same_cell hk).trans I.maximal_cell.symm),((P.mem_support _).mp hk).1⟩
  · rintro ⟨ha,hw⟩
    exact (P.active_iff _).mpr ⟨((I.active_family (hc k ha) hw).trans I.maximal_cell).le,hw⟩

theorem active_weighted (A : L → Prop)
    (hc : ∀ k, A k → I.dim (P.cell k) ≤ I.dim (I.attach I.top))
    (hf : ∀ k, P.cell k = I.attach I.top → A k) (m : L → ℕ) :
    (∑ k with A k, m k * weight S φ k) =
      ∑ k ∈ P.support, m k * weight S φ k := by
  symm
  apply sum_subset
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,((I.active_support A hc hf k).mp hk).1⟩
  intro k hk hn
  have hw : weight S φ k = 0 := by
    by_contra h
    exact hn ((I.active_support A hc hf k).mpr ⟨(mem_filter.mp hk).2,h⟩)
  rw [hw,mul_zero]

/-- Corrected last formula of Counting Proposition 3.33. -/
theorem special_label (h : R.Leading i) :
    R.sp (I.attach I.top) = R.sp (P.cell i) := by
  rw [I.maximal_cell,P.same_cell h.retained]

/-- Exact criterion for omitting the operation of choosing the
special member. It can be tested by the fake degree *after* twisting. -/
theorem printed_iff (h : R.Leading i) :
    R.sp (I.attach I.top) = i ↔ P.a (P.cell i) = R.b i := by
  rw [I.special_label h,R.criterion]

/-- Corrected Lemma 3.35. The argument only uses the given ideal's
inclusion in the maximal one and strict dimension drop. -/
theorem maximal_iff (h : R.Leading i) (u : D.simples) :
    I.ann u = I.top ↔ R.sp (I.attach (I.ann u)) = R.sp (P.cell i) := by
  rw [← I.special_label h]
  constructor
  · rintro he
    rw [he]
  · intro he
    rcases (I.contains u).eq_or_lt with hh|hh
    · exact hh
    · exact ((I.strict u hh).ne (congrArg I.dim (R.injective he).symm)).elim

/-- A nonspecial twist disproves the printed test already at the
maximal ideal. The existence of the test object comes from I.hit. -/
theorem failure (h : R.Leading i) (hn : P.a (P.cell i) ≠ R.b i) :
    ∃ u, I.ann u = I.top ∧ R.sp (I.attach (I.ann u)) ≠ i := by
  obtain ⟨u,hu⟩ := I.hit
  exact ⟨u,hu,by rw [hu]; exact mt (I.printed_iff h).mp hn⟩

/-- Corrected Proposition 5.5. The predicate M is membership in the
prescribed class, E is the evaluation test and s the attached label.
Only live evaluations need an annihilator comparison. -/
theorem basal_iff (h : R.Leading i) (M E : Prop) (s : L)
    (live : M → E) (comparison : E → ∃ u, s = R.sp (I.attach (I.ann u)) ∧
      (M ↔ I.ann u = I.top)) :
    M ↔ s = R.sp (P.cell i) ∧ E := by
  constructor
  · intro hm
    obtain ⟨u,hu,hann⟩ := comparison (live hm)
    exact ⟨hu.trans ((I.maximal_iff h u).mp (hann.mp hm)),live hm⟩
  · rintro ⟨hs,he⟩
    obtain ⟨u,hu,hann⟩ := comparison he
    exact hann.mpr ((I.maximal_iff h u).mpr (hu.symm.trans hs))

end HighestWall.Primitive
end BMSZ.Counting.Continuation.IntegralCells
