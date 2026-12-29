import CombUnipotent.Howe.SignedExchange
import CombUnipotent.Theory.JAMSRootHalfSum
import CombUnipotent.Theory.JAMSFlagRelations

/-! # The half sum of positive roots and the shifted character under the middle exchange -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open Finset BMSZ.Howe.CenterIndex

theorem sum_leading (d : Fin n → ℂ) :
    (∑ i : Fin n, if i.val < n / 2 then d i else 0) = ∑ i : Fin (n/2), d (first i) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ ↦ first i) (fun i _ ↦ mem_filter.mpr ⟨mem_univ _,i.isLt⟩)
    (fun _ _ _ _ e ↦ first_injective e) ?_ (fun _ _ ↦ rfl)
  intro j hj
  exact ⟨⟨j.val,(mem_filter.mp hj).2⟩,mem_univ _,rfl⟩

def rhoList (f : Family) (n : ℕ) (i : Fin (n/2)) : ℂ := (f.twiceRho n i.val : ℂ) / 2

theorem rho_spectral (hc : classicalSize f n) :
    (matrixRoots f n).rho = spectral f n (rhoList f n) := by
  refine LinearMap.ext (fun H : matrixDiagonal f n ↦ ?_)
  refine Eq.trans ?_ (spectral_apply (rhoList f n) H).symm
  rw [rho_eq_slots hc H,reflected_slot_sum hc (fun j ↦ H.val.val j j)
    (classical_diagonal_rev hc H.val),
    sum_leading (fun i ↦ (f.twiceRho n i.val : ℂ) * H.val.val i i),
    mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [rhoList,first]
  ring

theorem switch_spectral {i : Fin (n/2)} (l : Fin (n/2) → ℂ)
    (X Y : matrixUpper .orthogonal n)
    (h : Y.val = onLie (switchGroup (first i)) X.val) :
    spectral .orthogonal n (signChange i l) (upperProjection .orthogonal n Y) =
      spectral .orthogonal n l (upperProjection .orthogonal n X) := by
  rw [spectral_apply,spectral_apply]
  apply sum_congr rfl
  intro j _
  rw [upperProjection_diag,upperProjection_diag,h,switchGroup_entry]
  by_cases e : j = i
  · subst j
    simp only [switch,Equiv.swap_apply_left,signChange,ite_true,
      classical_diagonal_rev (Or.inl rfl : classicalSize .orthogonal n),neg_mul_neg]
  simp [switch,Equiv.swap_apply_of_ne_of_ne (first_injective.ne e) (first_ne_rev j i),
    signChange,e]

theorem switch_rho (hn : Even n) {i : Fin (n/2)} (hi : i.val+1 = n/2) :
    signChange i (rhoList .orthogonal n) = rhoList .orthogonal n := by
  ext j
  by_cases e : j = i
  · subst j
    have h : (n:ℤ) - 2 - 2 * i.val = 0 := by
      obtain ⟨a,ha⟩ := hn
      omega
    simp [signChange,rhoList,twiceRho,h]
  simp [signChange,e]

end BMSZ.Theory.Paper.JAMS.Family
