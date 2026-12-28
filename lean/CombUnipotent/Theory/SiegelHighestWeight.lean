import CombUnipotent.Theory.SiegelOneRows

/-! # Weights in a basis paired in reverse order -/

noncomputable section

namespace BMSZ.Theory.SiegelHighest
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
open SiegelCasimir
variable {m n : ℕ} {b : Bool} {x : Fin n → ℕ} {i j : Fin m}

def pad (x : Fin n → ℕ) (i : Fin m) : ℂ :=
  if h : i.val < n then x ⟨i.val,h⟩ else 0

def weight (x : Fin n → ℕ) (i : Fin m) : ℂ := pad x i - pad x i.rev

theorem flip (x : Fin n → ℕ) (i : Fin m) : weight x i.rev = -weight x i := by
  simp only [weight,Fin.rev_rev,neg_sub]

variable (h : 2*n ≤ m)

theorem low (i : Fin n) :
    Fin.castLE (show n ≤ m by omega) i < (Fin.castLE (by omega) i).rev := by
  rw [Fin.lt_def,Fin.val_rev]
  simp only [Fin.val_castLE]
  omega

theorem start (x : Fin n → ℕ) (i : Fin n) :
    weight x (Fin.castLE (show n ≤ m by omega) i) = (x i:ℂ) := by
  have hi := i.isLt
  simp only [weight,pad,Fin.val_castLE,Fin.val_rev,dite_eq_left hi,Fin.eta,
    dite_eq_right (show ¬m - (i.val+1) < n by omega),sub_zero]

theorem initial (x : Fin n → ℕ) (F : Fin m → ℂ) :
    (∑ i, pad x i * F i) =
      ∑ i, (x i:ℂ) * F (Fin.castLE (by omega) i) := by
  have he : n ≤ m := by omega
  let e := Fin.castLEEmb he
  have hx : ∑ i ∈ Finset.univ.map e, pad x i * F i = ∑ i, pad x i * F i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hu : ¬i.val < n := fun h ↦ hi (Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩)
    rw [pad,dite_eq_right hu,zero_mul]
  rw [← hx,Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (e i).val < n := i.isLt
  rw [pad,dite_eq_left hi]
  rfl

theorem pair (x : Fin n → ℕ) (F : Fin m → ℂ) :
    (∑ i, weight x i * F i) =
      ∑ i, (x i:ℂ) * (F (Fin.castLE (by omega) i) - F (Fin.castLE (by omega) i).rev) := by
  have hw : (∑ i, pad x i.rev * F i) = ∑ i, pad x i * F i.rev := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i ↦ pad x i.rev * F i)]
    simp
  simp only [weight,sub_mul,mul_sub,Finset.sum_sub_distrib,hw,initial h x F,
    initial h x (fun i ↦ F i.rev)]

end BMSZ.Theory.SiegelHighest
