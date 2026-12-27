import CombUnipotent.Analysis.IntegralTenDirections
import CombUnipotent.Analysis.InductionGrowth

/-! # The half-neutral parameter with repetitions and zero coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

namespace Neutral
open RootDensity


/-- The coordinates are stored at twice their actual values. -/
def rowWeights (m : ℕ) : List ℕ :=
  (List.range (m/2)).map fun i ↦ m-1-2*i

def positives (xs : DualPart) : List ℕ := xs.flatMap rowWeights

def zeros (xs : DualPart) : ℕ := xs.sum / 2 - (positives xs).length

def parameter (xs : DualPart) : List ℕ := positives xs ++ List.replicate (zeros xs) 0

@[simp] theorem row_length (m : ℕ) : (rowWeights m).length = m / 2 := by
  simp [rowWeights]

@[simp] theorem positives_cons (x : ℕ) (xs : DualPart) :
    positives (x :: xs) = rowWeights x ++ positives xs := rfl

theorem positive (xs : DualPart) : ∀ a ∈ positives xs, 0 < a := by
  intro a ha
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hj
  omega

theorem length_le (xs : DualPart) : (positives xs).length ≤ xs.sum/2 := by
  induction xs with
  | nil => simp [positives]
  | cons x xs ih =>
    rw [positives_cons,List.length_append,row_length,List.sum_cons]
    omega

@[simp] theorem length (xs : DualPart) : (parameter xs).length = xs.sum/2 := by
  simp only [parameter,zeros,List.length_append,List.length_replicate]
  have := length_le xs
  omega

/-- Weight decomposition on the irreducible sl₂ block of dimension m. -/
def spectrum (m : ℕ) : List ℤ := (List.range m).map fun i : ℕ ↦ (m : ℤ)-1-2*i

def reflect (σ : List ℕ) : List ℤ := σ.flatMap fun i : ℕ ↦ [(i : ℤ),-(i : ℤ)]

theorem row_succ (m : ℕ) : rowWeights (m+2) = (m+1) :: rowWeights m := by
  have h : (m+2)/2 = m/2 + 1 := by omega
  simp only [rowWeights,h,List.range_succ_eq_map,List.map_cons,List.map_map,
    Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  omega

theorem spectrum_succ (m : ℕ) :
    (spectrum (m+2)).Perm ((m+1 : ℤ) :: -(m+1 : ℤ) :: spectrum m) := by
  have e : spectrum (m+2) = (m+1 : ℤ) :: (spectrum m ++ [-(m+1 : ℤ)]) := by
    unfold spectrum
    rw [List.range_succ,List.range_succ_eq_map,List.map_append,List.map_cons,List.map_map]
    simp only [List.map_singleton,List.cons_append,Function.comp_def]
    congr 1
    · omega
    congr 1
    · apply List.map_congr_left
      intro i _
      omega
    · congr 1
      omega
  rw [e]
  exact List.Perm.cons _ List.perm_append_comm

theorem spectrum_split (m : ℕ) :
    (spectrum m).Perm (reflect (rowWeights m) ++ List.replicate (m%2) 0) := by
  match m with
  | 0 => exact List.Perm.refl _
  | 1 => norm_num [spectrum,reflect,rowWeights,List.range_succ]
  | m+2 =>
    rw [row_succ,show (m+2)%2 = m%2 by omega]
    exact (spectrum_succ m).trans (by
      simp only [reflect,List.flatMap_cons,List.cons_append,List.nil_append,Nat.cast_add,
        Nat.cast_one]
      exact List.Perm.cons _ (List.Perm.cons _ (spectrum_split m)))

def unpaired (xs : DualPart) := xs.sum - 2*(positives xs).length

theorem spectrum_list (xs : DualPart) :
    (xs.flatMap spectrum).Perm (reflect (positives xs) ++ List.replicate (unpaired xs) 0) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons m xs ih =>
    have hu : unpaired (m :: xs) = m%2 + unpaired xs := by
      simp only [unpaired,List.sum_cons,positives_cons,List.length_append,row_length]
      have := length_le xs
      omega
    rw [List.flatMap_cons,positives_cons,hu,List.replicate_add]
    apply ((spectrum_split m).append ih).trans
    unfold reflect
    rw [List.flatMap_append]
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

theorem reflect_zeros (k : ℕ) :
    reflect (List.replicate k 0) = List.replicate (2*k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,show 2*(k+1) = 2*k+1+1 by omega,List.replicate_succ,
      List.replicate_succ,← ih]
    rfl

/-- Recover the weights of the standard representation. One extra zero
is necessary for a dual orthogonal space of odd dimension. -/
theorem half_neutral (xs : DualPart) :
    (xs.flatMap spectrum).Perm (reflect (parameter xs) ++ List.replicate (xs.sum%2) 0) := by
  have hu : unpaired xs = 2 * zeros xs + xs.sum%2 := by
    have := length_le xs
    unfold unpaired zeros
    omega
  have he : reflect (parameter xs) =
      reflect (positives xs) ++ reflect (List.replicate (zeros xs) 0) :=
    List.flatMap_append
  rw [he,reflect_zeros,List.append_assoc,← List.replicate_add,← hu]
  exact spectrum_list xs

end Neutral

end InductionStep

end BMSZ.Analysis.SectionTen
