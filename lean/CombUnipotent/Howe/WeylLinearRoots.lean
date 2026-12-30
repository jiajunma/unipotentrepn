import CombUnipotent.Theory.JAMSMatrixRoots
import CombUnipotent.Theory.JAMSExponential
import CombUnipotent.Theory.JAMSLinearRho
import CombUnipotent.Theory.JAMSNeutralFunctional

/-! # Actual type A positive roots and the half sum in column order -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.Family Module
open scoped Classical
set_option maxHeartbeats 850000
variable {n : ℕ}

/-- A coordinate idempotent of the original matrix Cartan. -/
def linearCoordinate (i : Fin n) : matrixDiagonal .linear n :=
  ⟨⟨Matrix.diagonal (fun j ↦ if j = i then (1 : ℂ) else 0), linear_full_matrix _⟩,
    Matrix.isDiag_diagonal _⟩

theorem at_coordinate (i j k : Fin n) :
    entryWeight .linear i j (linearCoordinate k) =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  unfold entryWeight linearCoordinate
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Matrix.diagonal_apply_eq]

theorem linear_entry_inj {i j k l : Fin n} (h : i < j) (_g : k < l)
    (he : entryWeight .linear i j = entryWeight .linear k l) : i = k ∧ j = l := by
  have hp := DFunLike.congr_fun he (linearCoordinate i)
  have hm := DFunLike.congr_fun he (linearCoordinate j)
  rw [at_coordinate,at_coordinate,ite_eq_left rfl,ite_eq_right h.ne'] at hp
  rw [at_coordinate,at_coordinate,ite_eq_left rfl,ite_eq_right h.ne] at hm
  constructor
  · by_contra hn
    rw [ite_eq_right (Ne.symm hn)] at hp
    split_ifs at hp <;> norm_num at hp
  · by_contra hn
    rw [ite_eq_right (Ne.symm hn)] at hm
    split_ifs at hm <;> norm_num at hm

theorem linear_entry_positive {i j : Fin n} (h : i < j) :
    entryWeight .linear i j ∈ (matrixRoots .linear n).positive := by
  let x : Family.linear.Lie n := ⟨Matrix.single i j 1,linear_full_matrix _⟩
  have support (k l : Fin n) (hx : x.val k l ≠ 0) : i = k ∧ j = l := by
    change Matrix.single i j (1 : ℂ) k l ≠ 0 at hx
    by_contra hn
    simp [hn] at hx
  apply (matrixRoots .linear n).complete _ |>.mpr
  refine (positive_matrix_iff _).mpr ⟨entryWeight_ne_zero h.ne,x,?_,?_,?_⟩
  · intro k l hkl
    by_contra hn
    obtain ⟨rfl,rfl⟩ := support k l hn
    exact h.not_ge (le_of_lt hkl)
  · intro hz
    have eq := congrArg (fun z : Family.linear.Lie n ↦ z.val i j) hz
    change Matrix.single i j (1 : ℂ) i j = 0 at eq
    simp at eq
  intro k l hx
  obtain ⟨rfl,rfl⟩ := support k l hx
  rfl

theorem linear_positive_entry {α : (matrixFlag .linear n).Weight}
    (ha : α ∈ (matrixRoots .linear n).positive) :
    ∃ i j : Fin n, i < j ∧ α = entryWeight .linear i j := by
  obtain ⟨hn,x,hb,hx,he⟩ := (positive_matrix_iff _).mp ((matrixRoots .linear n).complete _ |>.mp ha)
  obtain ⟨i,j,hij⟩ := matrix_nonzero_entry hx
  have eq := he i j hij
  refine ⟨i,j,?_,eq⟩
  rcases lt_trichotomy i j with h|h|h
  · exact h
  · subst j
    exact False.elim (hn (eq.trans (entryWeight_zero i)))
  · exact False.elim (hij (hb h))

theorem linear_entry_sum (H : matrixDiagonal .linear n) :
    (∑ α ∈ (matrixRoots .linear n).positive, α H) =
      ∑ i, ∑ j, if i < j then H.val.val i i - H.val.val j j else 0 := by
  let U := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun a ↦ a.1 < a.2
  have h (a : Fin n × Fin n) : a ∈ U ↔ a.1 < a.2 := by simp [U]
  symm
  refine Eq.trans (b := ∑ a ∈ U, (H.val.val a.1 a.1 - H.val.val a.2 a.2)) ?_ ?_
  · unfold U
    rw [Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_bij (fun a _ ↦ entryWeight .linear a.1 a.2)
    (fun a ha ↦ linear_entry_positive ((h a).mp ha)) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha b hb he
    exact Prod.ext (linear_entry_inj ((h a).mp ha) ((h b).mp hb) he).1
      (linear_entry_inj ((h a).mp ha) ((h b).mp hb) he).2
  intro α ha
  obtain ⟨i,j,hij,rfl⟩ := linear_positive_entry ha
  exact ⟨(i,j),(h _).mpr hij,rfl⟩

theorem linear_matrix_rho (H : matrixDiagonal .linear n) :
    (matrixRoots .linear n).rho H = (2 : ℂ)⁻¹ *
      ∑ i : Fin n, (Family.linear.twiceRho n i.val : ℂ) * H.val.val i i := by
  let U : Finset (Module.Dual ℂ (matrixDiagonal .linear n)) := (matrixRoots .linear n).positive
  change (2 : ℂ)⁻¹ * (∑ α ∈ U, α) H = _
  rw [LinearMap.sum_apply]
  have h : (∑ α ∈ U, α H) = ∑ i, ∑ j, if i < j then H.val.val i i - H.val.val j j else 0 :=
    linear_entry_sum H
  rw [h,
    root_sum_split (fun i ↦ H.val.val i i),← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [upper_count (fun j ↦ H.val.val j j),lower_count (fun j ↦ H.val.val j j),
    ← sub_mul,signed_count]

end BMSZ.Theory.CentralTrace
