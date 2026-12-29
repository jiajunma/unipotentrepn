import CombUnipotent.LeviExtension.ColumnChart

/-! # Homogeneous pieces of a free polynomial block with shifted rows -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns

open MvPolynomial
variable {ι : Type}

/-- The row of degree a starts contributing in degree a. -/
def component (a k : ℕ) (p : Plane) : Plane :=
  if a ≤ k then homogeneousComponent (k - a) p else 0

theorem component_degree (a k : ℕ) (p : Plane) :
    (X (0 : Fin 2) ^ a * component a k p).IsHomogeneous k := by
  by_cases h : a ≤ k
  · rw [component,ite_eq_left h]
    have he := (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) a).mul
      (homogeneousComponent_isHomogeneous (k - a) p)
    rwa [Nat.add_sub_of_le h] at he
  · rw [component,ite_eq_right h,mul_zero]
    exact isHomogeneous_zero _ _ _

theorem component_sum (a N : ℕ) (p : Plane) (h : a + p.totalDegree < N) :
    (∑ k ∈ Finset.range N, component a k p) = p := by
  have he : N = a + (N - a) := by omega
  conv_lhs => rw [he,Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range a) (f := fun k ↦ component a k p)
    (fun k hk ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hk))),zero_add]
  calc
    _ = ∑ k ∈ Finset.range (N - a), homogeneousComponent k p := by
      apply Finset.sum_congr rfl
      intro k _
      simp [component]
    _ = ∑ k ∈ Finset.range (p.totalDegree + 1), homogeneousComponent k p := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      rw [Finset.mem_range] at hk
      exact homogeneousComponent_eq_zero _ _ (by omega)
    _ = p := sum_homogeneousComponent p

def piece (r : ι → ℕ) (k : ℕ) (v : ι → Plane) : ι → Plane :=
  fun i ↦ component (r i) k (v i)

theorem piece_sum [Fintype ι] (r : ι → ℕ) (v : ι → Plane) :
    ∃ N, (∑ k ∈ Finset.range N, piece r k v) = v := by
  let b := fun i ↦ r i + (v i).totalDegree
  refine ⟨Finset.univ.sup b + 1,?_⟩
  funext i
  rw [Finset.sum_apply]
  exact component_sum _ _ _ (Nat.lt_succ_of_le (Finset.le_sup (f := b) (Finset.mem_univ i)))

def GradedBlock (r : ι → ℕ) (A : Submodule Plane (ι → Plane)) : Prop :=
  ∀ v ∈ A, ∀ k, piece r k v ∈ A

end BMSZ.Theory.LeviExtension.Columns
