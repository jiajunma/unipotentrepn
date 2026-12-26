import CombUnipotent.Symmetric.Geometry
import CombUnipotent.Continuation.Vogan
import CombUnipotent.Continuation.Survivors

/-! # Type A two-sided cells and their translation to the wall -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
variable {n m : ℕ} {a : Index n m}
  {ρ : FDRep ℂ (S n × S m)} {U : Type}

/-- The type A input includes the classical weak Vogan duals and
the singleton theorem for two-sided families. It allows repetitions
of the same Specht constituent within a Harish-Chandra cell. -/
structure Cells (a : Index n m) (ρ : FDRep ℂ (S n × S m)) where
  cut : FDRep ℂ (S n × S m)
  C : Type
  [hc : Fintype C]
  cell : C → FDRep ℂ (S n × S m)
  label : C → Index n m
  total : ByCells (realize ρ) cell
  slice : ByCells (realize cut) (fun c : {c // allowed a (label c)} ↦ cell c.val)
  J : Type
  simple : J → S n × S m
  sign : S n × S m →* ℂ
  Ω : Type
  [order : PartialOrder Ω]
  family : Families (whole n m) simple sign Ω
  singleton : Function.Injective family.family
  dual (c : C) : family.Paired (realize (cell c)) (label c)

attribute [instance] Cells.hc Cells.order

namespace Cells
variable (D : Cells a ρ)

theorem only_label (c : D.C) (l : Index n m)
    (h : (whole n m).mult (realize (D.cell c)) l ≠ 0) : l = D.label c :=
  D.singleton (D.family.cor_4_24 (D.dual c) _ h)

def filtration : Cut (whole n m) (allowed a) D.C (realize ρ) (realize D.cut) where
  cells := D.cell
  special := D.label
  total := D.total
  slice := D.slice
  below c l hc hl := (D.only_label c l hl).symm ▸ hc

theorem compatible : D.filtration.Compatible := by
  intro c l hl
  change allowed a (D.label c) ↔ _
  rw [D.only_label c l hl]

abbrev Level := {c // allowed a (D.label c)}

abbrev WallBasis := Σ c, D.slice.I c

abbrev Translation (U : Type) :=
  Evaluation ((realize D.cut).comp (wall a)) D.WallBasis U (U → ℂ)

theorem count (e : D.Translation U) : Nat.card U = (whole n m).mult (realize ρ) a :=
  eq_7_2 D.filtration e D.compatible

def degree (c : D.C) := (whole n m).mult (realize (D.cell c)) (D.label c)

theorem at_cell (c : D.Level) :
    inducedMultiplicity (wall a) 1 (realize (D.cell c.val)) =
      if D.label c.val = a then D.degree c.val else 0 := by
  rw [(whole n m).induction]
  rw [sum_eq_single (D.label c.val)]
  · have hw := weight_eq a (D.label c.val)
    rw [ite_eq_left c.prop] at hw
    change D.degree c.val * Continuation.weight (whole n m) (wall a) (D.label c.val) = _
    rw [hw,mul_ite,mul_one,mul_zero]
  · intro l _ hn
    rw [show (whole n m).mult (realize (D.cell c.val)) l = 0 from
      by_contra (hn ∘ D.only_label c.val l),zero_mul]
  · simp

end Cells

end BMSZ.Counting.Symmetric
