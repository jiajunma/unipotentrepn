import CombUnipotent.Continuation.RegularDiagonal

/-!
# The support of truncated induction at an integral parameter

Use the order of Geck (Comment. Math. Helv. 87 (2012), 905–927).
The two induction inputs below are Lemmas 3.2 and 3.3. The orbit
comparison in the application is Corollary 5.6 for the full Weyl group.
No multiplicity bound on stabilizer invariants is assumed.
-/

noncomputable section
namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
  [Fintype L] [PartialOrder Ω]

/-- The order on two-sided cells is by inclusion of the closures of
their special orbits. The cell of the parabolic sign is viewed in the
ambient group. The base label is after the sign twist. Its twist is
a retained constituent, for example the one given by small j. -/
structure IntegralCells (S : Resolution G L) (φ : H →* G) (Ω : Type) [PartialOrder Ω] where
  χ : G →* ℂ
  j : L → L
  act : ∀ l, (S.action (j l)).Equiv (twist χ (S.action l))
  cell : L → Ω
  a : Ω → ℕ
  n : ℕ
  levi : Ω
  reverse : ∀ i k, cell (j i) ≤ cell (j k) ↔ cell k ≤ cell i
  induce : ∀ i, inducedMultiplicity φ (χ.comp φ) (S.action i) ≠ 0 → cell i ≤ levi
  truncate : ∀ i, inducedMultiplicity φ (χ.comp φ) (S.action i) ≠ 0 →
    a (cell i) = n → cell i = levi
  base : L
  occurs : inducedMultiplicity φ (χ.comp φ) (S.action (j base)) ≠ 0
  degree : a (cell (j base)) = n

namespace IntegralCells
variable {S : Resolution G L} {φ : H →* G} (P : IntegralCells S φ Ω)

/-- Definition 3.34, written with the a-value test before the twist. -/
def support : Finset L :=
  univ.filter fun i ↦ inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) ≠ 0 ∧
    P.a (P.cell (P.j i)) = P.n

theorem mem_support (i : L) :
    i ∈ P.support ↔ weight S φ i ≠ 0 ∧ P.a (P.cell (P.j i)) = P.n := by
  simp only [support,mem_filter,mem_univ,true_and,sign_restriction P.χ P.j P.act]

omit [Finite H] in
theorem base_cell : P.cell (P.j P.base) = P.levi :=
  P.truncate _ P.occurs P.degree

/-- Every nonzero term lies above the base family in closure order. -/
theorem above {i : L} (hi : weight S φ i ≠ 0) : P.cell P.base ≤ P.cell i := by
  apply (P.reverse i P.base).mp
  rw [P.base_cell]
  apply P.induce
  rwa [sign_restriction P.χ P.j P.act]

theorem same_cell {i : L} (hi : i ∈ P.support) : P.cell i = P.cell P.base := by
  obtain ⟨hw,hd⟩ := (P.mem_support i).mp hi
  refine le_antisymm ((P.reverse P.base i).mp ?_) (P.above hw)
  have hm : inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) ≠ 0 := by
    rwa [sign_restriction P.χ P.j P.act]
  rw [P.base_cell,P.truncate _ hm hd]

/-- A separate type specification in terms of the two restriction
multiplicities. The support set and the active predicate are expanded. -/
def supportSpec {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
    (P : IntegralCells S φ Ω) (i : L) : Prop :=
  (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) ≠ 0 ∧
    P.a (P.cell (P.j i)) = P.n) ↔
  P.cell i ≤ P.cell P.base ∧ inducedMultiplicity φ 1 (S.action i) ≠ 0

theorem active_iff (i : L) :
    i ∈ P.support ↔ Active S (fun k ↦ P.cell k ≤ P.cell P.base) φ i := by
  constructor
  · intro hi
    exact ⟨(P.same_cell hi).le,((P.mem_support i).mp hi).1⟩
  · rintro ⟨hc,hw⟩
    have h : P.cell (P.j i) = P.cell (P.j P.base) :=
      le_antisymm ((P.reverse _ _).mpr (P.above hw)) ((P.reverse _ _).mpr hc)
    exact (P.mem_support i).mpr ⟨hw,by rw [h,P.degree]⟩

theorem restriction_iff (i : L) :
    (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) ≠ 0 ∧
      P.a (P.cell (P.j i)) = P.n) ↔
    P.cell i ≤ P.cell P.base ∧ inducedMultiplicity φ 1 (S.action i) ≠ 0 := by
  simpa only [support,mem_filter,mem_univ,true_and,Active,weight] using P.active_iff i

/-- Replace the geometric cutoff by the support but keep the weights.
The coefficient can absorb a second stabilizer multiplicity. -/
theorem weighted (A : L → Prop) (hA : ∀ i, A i ↔ P.cell i ≤ P.cell P.base)
    (m : L → ℕ) :
    (∑ i with A i, m i * weight S φ i) =
      ∑ i ∈ P.support, m i * weight S φ i := by
  symm
  apply sum_subset
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hA i).mpr ((P.active_iff i).mp hi).1⟩
  intro i hi hn
  have hw : weight S φ i = 0 := by
    by_contra h
    exact hn ((P.active_iff i).mpr ⟨(hA i).mp (mem_filter.mp hi).2,h⟩)
  rw [hw,mul_zero]


omit [Fintype L] in
/-- If there is a single exceptional multiplicity, the deviation of
the diagonal count from the cardinality is its square minus one. -/
theorem one_heavy (I : Finset L) (f : L → ℕ) {k : L} (hk : k ∈ I)
    (h : ∀ i ∈ I, i ≠ k → f i = 1) :
    (∑ i ∈ I, f i ^ 2) + 1 = I.card + f k ^ 2 := by
  have ht : (∑ i ∈ I.erase k, f i ^ 2) = (I.erase k).card := by
    rw [card_eq_sum_ones]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_erase.mp hi).2 (mem_erase.mp hi).1,one_pow]
  have he := sum_erase_add _ (fun i ↦ f i ^ 2) hk
  rw [ht] at he
  have hc := card_erase_add_one hk
  omega

open RegularDiagonal
variable {C X V B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (G × G) V} {τ : Representation ℂ (G × G) X}
  {A : L × L → Prop} {T : Finset (L × L)}

omit [Finite H] in
theorem printed (hr : ρ.character = (regular G).character)
    (hs : ∀ i, (i,i) ∈ T ↔ i ∈ P.support) :
    (∑ p ∈ T, (pairs S).mult ρ p) = P.support.card := by
  rw [RegularDiagonal.printed S hr]
  exact congrArg Finset.card (by ext i; simp [hs])

theorem squares (D : Cut (pairs S) A C ρ τ)
    (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : D.Compatible) (hr : ρ.character = (regular G).character)
    (ha : ∀ i, A (i,i) ↔ P.cell i ≤ P.cell P.base) :
    Nat.card U = ∑ i ∈ P.support, weight S φ i ^ 2 := by
  rw [RegularDiagonal.count S φ D e h hr]
  simpa only [pow_two] using P.weighted (fun i ↦ A (i,i)) ha (weight S φ)

theorem sign_squares (D : Cut (pairs S) A C ρ τ)
    (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : D.Compatible) (hr : ρ.character = (regular G).character)
    (ha : ∀ i, A (i,i) ↔ P.cell i ≤ P.cell P.base) :
    Nat.card U = ∑ i ∈ P.support,
      (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i))) ^ 2 := by
  simp only [sign_restriction P.χ P.j P.act]
  exact P.squares D e h hr ha

/-- Exact comparison, using sign multiplicities as listed in tables.
No particular Weyl group, label or cardinality is built into the proof. -/
theorem exact_gap (D : Cut (pairs S) A C ρ τ)
    (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : D.Compatible) (hr : ρ.character = (regular G).character)
    (ha : ∀ i, A (i,i) ↔ P.cell i ≤ P.cell P.base)
    (hs : ∀ i, (i,i) ∈ T ↔ i ∈ P.support)
    {k : L} (hk : k ∈ P.support)
    (h1 : ∀ i ∈ P.support, i ≠ k →
      inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) = 1) :
    Nat.card U + 1 = (∑ p ∈ T, (pairs S).mult ρ p) +
      (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j k))) ^ 2 := by
  rw [P.printed hr hs,P.sign_squares D e h hr ha]
  exact one_heavy _ (fun i ↦ inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i))) hk h1

end IntegralCells
end BMSZ.Counting.Continuation
