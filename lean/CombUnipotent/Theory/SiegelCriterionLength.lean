import CombUnipotent.Theory.SiegelResidualRallis

/-! # Direct sums from the same length test as the residual sequence -/

noncomputable section

namespace BMSZ.Theory.SiegelCriterion
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult

def length (s : Kind) (k : ℕ) : ℕ :=
  match s with
  | .B | .D | .Cstar => k + 1
  | .C | .M => 2
  | .Dstar => 1

theorem ordinary_count (s : Kind) (h : s = .B ∨ s = .D) (n : ℕ) :
    (signatures s n).card = n + 1 := by
  have ht (z : Signs) : z ∈ signatures s n ↔ z.1 + z.2 = n := by
    rcases h with rfl|rfl <;> simp [quaternionic]
  let e : Fin (n+1) ≃ ↥(signatures s n) := {
    toFun i := ⟨(i,n-i.val),(ht _).mpr (by dsimp; omega)⟩
    invFun z := ⟨z.val.1,by have := (ht _).mp z.prop; omega⟩
    left_inv i := rfl
    right_inv z := by
      apply Subtype.ext
      have := (ht _).mp z.prop
      apply Prod.ext <;> dsimp
      omega }
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

theorem count (hs : s ≠ .Cstar) (xs : DualPart) :
    Fintype.card (Cases s xs) = length s xs.sum := by
  simp only [Cases,Fintype.card_coe]
  cases s <;> simp_all [SectionTen.tests,oddFree,length,ordinary_count]

theorem exhaustive (hs : s ≠ .Cstar) (e : ∀ j, Copy P j) (hc : ClosedSum P) (ha : Separate P)
    (hl : SiegelResidual.AtMost (act P) (length s xs.sum)) :
    Function.Surjective (joint P e) := by
  have hv (j) : ∃ v : F.space j, v ≠ 0 := by
    refine ⟨SiegelRankOne.vector F j,fun h ↦ (e j).nonzero ?_⟩
    rw [h,map_zero]
  have h₁ := SiegelResidual.stage_chain (joint P e) hv
    (SiegelFrobenius.injective P e (closed_of_sum P hc) ha) (compatible P e) hc
  have h₂ : SiegelResidual.Chain (act P) ⊤ ⊤ 0 :=
    .start ⟨by rw [Submodule.top_coe]; exact isClosed_univ,fun _ _ _ ↦ Submodule.mem_top⟩
  have he := SiegelResidual.saturated h₁ h₂ le_top (by rwa [Nat.add_zero,count hs])
  exact LinearMap.range_eq_top.mp he.symm

theorem direct (hs : s ≠ .Cstar) (h : Boundary P) (hc : ClosedSum P) (ha : Separate P)
    (hl : SiegelResidual.AtMost (act P) (length s xs.sum)) : P.Decomposition := by
  let e := fun i ↦ Classical.choice (copy P i h)
  exact .direct hs (joint P e)
    ⟨SiegelFrobenius.injective P e (closed_of_sum P hc) ha,exhaustive P hs e hc ha hl⟩
    (compatible P e)

end BMSZ.Theory.SiegelCriterion
