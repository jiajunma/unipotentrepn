import CombUnipotent.Continuation.Goldie

/-! # Edge transport from (4.16) to Hypothesis 4.15 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {J I : Type} {r : J → G} {χ : G →* ℂ} {ρ : Representation ℂ G V}
  {E L : Type}

/-- The rank two operation before passage to left cells, read off
from the simple-reflection matrix in the basal basis. -/
def Graph.edge (M : Graph r χ ρ I) (α β : J) (i : I) : Set I :=
  {k | α ∉ M.descent i ∧ β ∈ M.descent i ∧ α ∈ M.descent k ∧
       β ∉ M.descent k ∧ M.b.coord k (ρ (r α) (M.b i)) ≠ 0}

/-- Directed edge labels include the four D₄ operations when applicable.
Here I indexes the basal elements of one Harish-Chandra cell and L the
left cells of its associated double cell. -/
structure Edges (I L E : Type) where
  left : I → L
  source : E → I → Set I
  target : E → L → Set L
  eq_4_16 (e : E) (i : I) : left '' source e i = target e (left i)

namespace Edges
variable (P : Edges I L E)

def step (l m : L) := ∃ e, m ∈ P.target e l

/-- The external connectivity assertion for the classical Weyl groups. -/
def Connected : Prop := ∀ l m, Relation.ReflTransGen P.step l m

theorem lift_step {i : I} {m : L} (h : P.step (P.left i) m) :
    ∃ j, P.left j = m := by
  obtain ⟨e,he⟩ := h
  rw [← P.eq_4_16] at he
  obtain ⟨j,_,hj⟩ := he
  exact ⟨j,hj⟩

theorem lift_path {l m : L} (h : Relation.ReflTransGen P.step l m)
    (hl : ∃ i, P.left i = l) : ∃ i, P.left i = m := by
  induction h with
  | refl => exact hl
  | tail _ h ih =>
    obtain ⟨i,rfl⟩ := ih
    exact P.lift_step h

theorem covers [Nonempty I] (h : P.Connected) : Function.Surjective P.left := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact fun l ↦ P.lift_path (h (P.left i) l) ⟨i,rfl⟩

theorem prop_4_17 [Nonempty I] (h : P.Connected)
    {d : I → Set J} {δ : L → Set J} (hd : ∀ i, d i = δ (P.left i)) :
    Set.range d = Set.range δ := by
  rw [show d = δ ∘ P.left from funext hd,Set.range_comp,(P.covers h).range_eq,Set.image_univ]

theorem tau_eq [Finite G] [Fintype I] [Nonempty I]
    (h : P.Connected) (M : Graph r χ ρ I) {δ : L → Set J}
    (hd : ∀ i, M.descent i = δ (P.left i)) :
    tau r χ ρ = Set.range δ :=
  M.tau_eq.trans (P.prop_4_17 h hd)

theorem special_tau [Finite G] [Fintype I] [Nonempty I] [Fintype L]
    {X W K : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]
    [Finite K] {σ : Representation ℂ G W} {τ : Representation ℂ G X}
    {N : Graph r χ τ K} (h : P.Connected) (M : Graph r χ ρ I)
    (A : Goldie N σ L) (hd : ∀ i, M.descent i = A.desc (P.left i)) :
    tau r χ ρ = tau r χ σ :=
  (P.tau_eq h M hd).trans A.graph.tau_eq.symm

end Edges

end BMSZ.Counting.Continuation
