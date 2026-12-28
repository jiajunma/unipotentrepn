import CombUnipotent.Theory.SiegelResidualKernel

/-! # The two signature lists have total length k+1 -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult

theorem cstar_test (n : ℕ) (a : Signs) :
    a ∈ signatures .Cstar n ↔ a.1+a.2 = n ∧ bothEven a := by simp [quaternionic]

def enumerate (n : ℕ) (hn : n % 2 = 0) :
    Fin (n / 2 + 1) ≃ ↥(signatures .Cstar n) where
  toFun j := ⟨(2 * j.val,n - 2 * j.val),(cstar_test _ _).mpr (by
    simp only [bothEven]
    omega)⟩
  invFun a := ⟨a.val.1 / 2,by
    have := (cstar_test _ _).mp a.prop
    omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp
    omega
  right_inv a := by
    apply Subtype.ext
    have h := (cstar_test _ _).mp a.prop
    unfold bothEven at h
    apply Prod.ext <;> dsimp <;> omega

theorem count (n : ℕ) (hn : n % 2 = 0) :
    (signatures .Cstar n).card = n / 2 + 1 := by
  have := Fintype.card_congr (enumerate n hn)
  simpa only [Fintype.card_fin,Fintype.card_coe] using this.symm

theorem both_counts (hs : s = .Cstar) (hk : 2 ≤ xs.sum) (he : xs.sum % 2 = 0) :
    Fintype.card (Cases s xs) + Fintype.card (Lower xs) = xs.sum + 1 := by
  subst s
  have hl : (xs.sum - 2) % 2 = 0 := by omega
  simp only [Cases,SectionTen.tests,oddFree,↓reduceIte,Fintype.card_coe,
    Lower,Finset.card_product,Finset.card_singleton,mul_one,count _ he,count _ hl]
  omega

theorem alternating (hs : s = .Cstar) (hk : 2 ≤ xs.sum)
    (i : Cases s xs) (r : Lower xs) :
    ((i.val.1.1 : ℤ) - i.val.1.2)/2 % 2 ≠ ((r.val.1 : ℤ) - r.val.2)/2 % 2 := by
  have ht : i.val ∈ SectionTen.tests s xs.sum := i.prop
  simp only [SectionTen.tests,hs,oddFree,↓reduceIte,Finset.mem_product] at ht
  have hu := (cstar_test _ _).mp ht.1
  have hl := (cstar_test _ _).mp r.prop
  unfold bothEven at hu hl
  omega

end BMSZ.Theory.SiegelResidual
