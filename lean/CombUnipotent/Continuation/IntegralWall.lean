import CombUnipotent.Continuation.IntegralSupport
import CombUnipotent.Continuation.Survivors

/-!
# Identifying the cutoff without assuming Counting Proposition 3.33

Restrict the regular highest weight bimodule to the right Weyl group.
For a two-sided cell, the constituents of that restriction are known
from Proposition 3.22(c). Translation to the wall then detects exactly
the families containing a label with stabilizer invariants. The geometric
inputs use Joseph's orbit formula and strict dimension drop.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.IntegralCells
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
  [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
  (P : IntegralCells S φ Ω)

/-- Inputs from the regular highest weight side. The representation
on each two-sided cell is restricted to the second Weyl group. The
basis of the target is indexed by simple highest weight modules on the
wall, and several of these modules may have the same annihilator. -/
structure HighestWall (P : IntegralCells S φ Ω) where
  family : Ω → FDRep ℂ G
  regular : FDRep ℂ G
  rows : ByCells (realize regular) family
  simples : Type
  [finite : Fintype simples]
  ev : Evaluation ((realize regular).comp φ) (Σ c, rows.I c) simples (simples → ℂ)
  basis : ev.basal = rows.basal
  constituent : ∀ c i, S.mult (realize (family c)) i ≠ 0 ↔ P.cell i = c

attribute [instance] HighestWall.finite

namespace HighestWall
variable {P} (D : P.HighestWall)

/-- This calculation does not require any comparison between real
Harish-Chandra cells and highest weight cells. -/
theorem on_family (c : Ω) :
    Nat.card (D.rows.Survivors D.ev c) =
      ∑ i, S.mult (realize (D.family c)) i * weight S φ i :=
  (D.rows.local_count D.ev D.basis c).trans (S.induction _ φ 1)

theorem survives_iff (c : Ω) :
    Nonempty (D.rows.Survivors D.ev c) ↔
      ∃ i, P.cell i = c ∧ weight S φ i ≠ 0 := by
  constructor
  · intro h
    have hp := Nat.card_pos (α := D.rows.Survivors D.ev c)
    rw [D.on_family] at hp
    by_contra hn
    exact hp.ne' (sum_eq_zero fun i _ ↦ by
      by_cases h₀ : S.mult (realize (D.family c)) i = 0
      · rw [h₀,zero_mul]
      have hw : weight S φ i = 0 := by
        by_contra h₁
        exact hn ⟨i,(D.constituent c i).mp h₀,h₁⟩
      rw [hw,mul_zero])
  · rintro ⟨i,hi,hw⟩
    have hm := (D.constituent c i).mpr hi
    have hp : 0 < Nat.card (D.rows.Survivors D.ev c) := by
      rw [D.on_family]
      apply lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hw))
      exact single_le_sum (f := fun l ↦ S.mult (realize (D.family c)) l * weight S φ l)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    rw [Nat.card_eq_fintype_card] at hp
    exact Fintype.card_pos_iff.mp hp

/-- All ideals here have the prescribed infinitesimal character.
The label of an ideal is its two-sided family, computed on any live
highest weight representative. -/
structure Primitive (D : P.HighestWall) (Z : Type) [PartialOrder Z] where
  ann : D.simples → Z
  top : Z
  contains : ∀ u, ann u ≤ top
  hit : ∃ u, ann u = top
  attach : Z → Ω
  compare : ∀ u, attach (ann u) = (D.ev.lift u).1
  dim : Ω → ℕ
  monotone : Monotone dim
  strict : ∀ u, ann u < top → dim (attach top) < dim (attach (ann u))

namespace Primitive
variable {D} {Z : Type} [PartialOrder Z] (I : D.Primitive Z)

/-- Test the orbit identification with no orbit comparison at a
cutoff and no real-group hypotheses among the arguments. -/
def maximalSpec {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
    {P : IntegralCells S φ Ω} {D : P.HighestWall}
    {Z : Type} [PartialOrder Z] (I : D.Primitive Z) : Prop :=
  I.attach I.top = P.cell P.base

theorem least (u : D.simples) : P.cell P.base ≤ I.attach (I.ann u) := by
  rw [I.compare]
  obtain ⟨i,hi,hw⟩ := (D.survives_iff (D.ev.lift u).1).mp ⟨u,rfl⟩
  exact hi ▸ P.above hw

/-- Strict dimension drop is used on the annihilator of one surviving
basis element, not on a sum of ideals. -/
theorem maximal_cell : I.attach I.top = P.cell P.base := by
  obtain ⟨t,ht⟩ := I.hit
  have hle := I.least t
  rw [ht] at hle
  have hw : weight S φ P.base ≠ 0 := by
    rw [← sign_restriction P.χ P.j P.act]
    exact P.occurs
  obtain ⟨⟨u,hu⟩⟩ := (D.survives_iff (P.cell P.base)).mpr ⟨P.base,rfl,hw⟩
  have he := (I.compare u).trans hu
  have htop : I.ann u = I.top := by
    rcases (I.contains u).eq_or_lt with h|h
    · exact h
    exact ((I.strict u h).not_ge (I.monotone (he.le.trans hle))).elim
  rwa [htop] at he

/-- Both directions of the orbit test after the ideal identification. -/
theorem maximal_support (A : L → Prop)
    (ha : ∀ i, A i ↔ P.cell i ≤ I.attach I.top) (i : L) :
    i ∈ P.support ↔ Active S A φ i := by
  rw [P.active_iff,Active,Active,ha,I.maximal_cell]

open RegularDiagonal
variable {C X V B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (G × G) V} {τ : Representation ℂ (G × G) X}
  {A : L × L → Prop} {T : Finset (L × L)}

/-- Independent statement with the diagonal module, its support and
the sign restriction written out. -/
def diagonalSpec {G H L Ω : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
    {P : IntegralCells S φ Ω} {D : P.HighestWall}
    {Z : Type} [PartialOrder Z] (I : D.Primitive Z)
    {C X V B U W : Type} [Fintype C]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (G × G) V} {τ : Representation ℂ (G × G) X}
    {A : L × L → Prop} (K : Cut (S.tensor (duals S)) A C ρ τ)
    (_ : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (_ : K.Compatible)
    (_ : ρ.character = (coind (diagonal G) (characterLine (1 : G →* ℂ))).character)
    (_ : ∀ i, A (i,i) ↔ P.cell i ≤ I.attach I.top) : Prop :=
  Nat.card U = ∑ i with inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) ≠ 0 ∧
      P.a (P.cell (P.j i)) = P.n,
    (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i))) ^ 2

theorem diagonal_count (K : Cut (pairs S) A C ρ τ)
    (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : K.Compatible) (hr : ρ.character = (RegularDiagonal.regular G).character)
    (ha : ∀ i, A (i,i) ↔ P.cell i ≤ I.attach I.top) :
    Nat.card U = ∑ i ∈ P.support,
      (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i))) ^ 2 := by
  rw [I.maximal_cell] at ha
  exact P.sign_squares K e h hr ha

theorem single_multiplicity (K : Cut (pairs S) A C ρ τ)
    (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : K.Compatible) (hr : ρ.character = (RegularDiagonal.regular G).character)
    (ha : ∀ i, A (i,i) ↔ P.cell i ≤ I.attach I.top)
    (hs : ∀ i, (i,i) ∈ T ↔ i ∈ P.support)
    {k : L} (hk : k ∈ P.support)
    (h1 : ∀ i ∈ P.support, i ≠ k →
      inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j i)) = 1) :
    Nat.card U + 1 = (∑ p ∈ T, (pairs S).mult ρ p) +
      (inducedMultiplicity φ (P.χ.comp φ) (S.action (P.j k))) ^ 2 := by
  rw [I.maximal_cell] at ha
  exact P.exact_gap K e h hr ha hs hk h1

end Primitive
end HighestWall
end BMSZ.Counting.Continuation.IntegralCells
