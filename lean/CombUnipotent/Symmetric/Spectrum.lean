import CombUnipotent.Symmetric.Dominance
import CombUnipotent.Symmetric.Prop74
import CombUnipotent.Continuation.Counting
import CombUnipotent.JInduction.Expansion

/-! # The Specht resolution and the two-factor stabilizer weight in (5.1) -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
variable {n m : ℕ} {x y : Nat.Partition n} {z w : Nat.Partition m} {P Q : YoungDiagram}

def resolution (n : ℕ) : Resolution (S n) (Nat.Partition n) where
  rep p := FDRep.of (young p)
  simple p := specht_irreducible (partitionTableau p)
  regular g := by
    convert regular_sum g using 1
    · rfl
    · split_ifs <;> rfl

abbrev Index (n m : ℕ) := Nat.Partition n × Nat.Partition m

def whole (n m : ℕ) := (resolution n).tensor (resolution m)

abbrev rowsOf (x : Nat.Partition n) := columnGroup (transposeTableau (partitionTableau x))

def wall (a : Index n m) : rowsOf a.1 × rowsOf a.2 →* S n × S m :=
  (rowsOf a.1).subtype.prodMap (rowsOf a.2).subtype

def allowed (a b : Index n m) : Prop :=
  Below (partitionDiagram a.1) (partitionDiagram a.2)
    (partitionDiagram b.1) (partitionDiagram b.2)

theorem allowed_self (a : Index n m) : allowed a a := fun _ ↦ le_rfl

theorem weight_pair (a b : Index n m) :
    Continuation.weight (whole n m) (wall a) b =
      Labels.pairRow (partitionTableau a.1) (partitionTableau a.2)
        (partitionTableau b.1) (partitionTableau b.2) := by
  have he : pairChar (1 : rowsOf a.1 →* ℂ) (1 : rowsOf a.2 →* ℂ) = 1 := by
    ext a; simp [pairChar]
  unfold Labels.pairRow
  rw [he]
  rfl

theorem weight_eq (a b : Index n m) :
    (if allowed a b then Continuation.weight (whole n m) (wall a) b else 0) =
      if b = a then 1 else 0 := by
  rw [weight_pair,allowed,restrict_eq_truncated,Labels.eq_7_7_label]
  simp only [partitionDiagram_injective.eq_iff,Prod.ext_iff]

abbrev point (P Q : YoungDiagram) : Index P.card Q.card := (part P,part Q)

theorem multiplicity_at (P Q : YoungDiagram) (ρ : FDRep ℂ (acting P Q)) :
    (whole _ _).mult (realize ρ) (point P Q) = coefficient P Q ρ := rfl

theorem kronecker (a b : Index n m) :
    (whole n m).mult ((whole n m).action a) b = if b = a then 1 else 0 := by
  change finrank ℂ ((outer (young b.1) (young b.2)).IntertwiningMap
    (outer (young a.1) (young a.2))) = _
  simp only [outer_hom,young_hom,Prod.ext_iff]
  split_ifs <;> simp_all

theorem eq_7_2 {C U B W : Type} [Fintype C] [AddCommGroup W] [Module ℂ W]
    {a : Index n m} {ρ τ : FDRep ℂ (S n × S m)}
    (D : Cut (whole n m) (allowed a) C (realize ρ) (realize τ))
    (e : Evaluation ((realize τ).comp (wall a)) B U W) (h : D.Compatible) :
    Nat.card U = (whole n m).mult (realize ρ) a := by
  rw [thm_5_3 D e h,sum_filter]
  simp_rw [← mul_ite_zero,weight_eq, mul_ite, mul_one,mul_zero]
  simp

end BMSZ.Counting.Symmetric
