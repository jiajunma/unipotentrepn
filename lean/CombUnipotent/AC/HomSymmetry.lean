import CombUnipotent.AC.HomWeights
import CombUnipotent.Howe.SignedCoroot

/-!
# Symmetry of the spectral evaluation at all complex weights

Read the linear coroot against the coordinate idempotents. The
trace-bracket calculation is the same as for the signed roots.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Theory.Paper.JAMS.Family Theory.CentralTrace Module
open BMSZ.Counting.Continuation.AV

variable {n : ℕ}

theorem coordinate_trace (i : Fin n) (x : Family.linear.Lie n) :
    ((linearCoordinate i).val.val * x.val).trace = x.val i i := by
  simp [linearCoordinate,Matrix.trace,Matrix.diagonal_mul]

theorem linear_coroot {i j : Fin n} (h : i < j) (l : Fin n → ℂ) :
    spectralWeight l ((matrixRoots .linear n).coroot (entryWeight .linear i j)) = l i - l j := by
  let R := matrixRoots .linear n
  let α := entryWeight .linear i j
  let H : matrixDiagonal .linear n := R.coroot α
  have ha : α ∈ R.positive := linear_entry_positive h
  obtain ⟨e,y,he,_,hb⟩ := R.root_pair α ha
  let X : Family.linear.Lie n := e
  let Y : Family.linear.Lie n := y
  let c := (X.val * Y.val).trace
  have hs (a : Fin n) : H.val.val a a =
      c * ((if i = a then 1 else 0) - (if j = a then 1 else 0)) := by
    have hk : ⁅(linearCoordinate a).val,X⁆ = α (linearCoordinate a) • X := he.2 _
    have hg : ⁅X,Y⁆ = H.val := hb
    have hv := trace_bracket (linearCoordinate a).val X Y
    rw [coordinate_trace,hg,hk] at hv
    change _ = ((entryWeight .linear i j (linearCoordinate a) • X.val) * Y.val).trace at hv
    rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,at_coordinate,mul_comm] at hv
    exact hv
  have hp : H.val.val i i - H.val.val j j = 2 := R.pair α ha
  rw [hs,hs,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right h.ne,ite_eq_right h.ne'] at hp
  have hc : c = 1 := by linear_combination (1/2 : ℂ) * hp
  rw [spectral_apply l H]
  change ∑ a, l a * H.val.val a a = _
  simp [hs,hc,mul_sub,Finset.sum_sub_distrib]

theorem character_swap {i j : Fin n} (h : i < j) (l : Fin n → ℂ) :
    charAt l = charAt (l ∘ Equiv.swap i j) := by
  let R := matrixRoots .linear n
  have ht : charAt l = R.canonical.χ (spectralWeight l -
      spectralWeight l (R.coroot (entryWeight .linear i j)) • entryWeight .linear i j) :=
    R.character_invariant _ _ (R.reflection ⟨_,linear_entry_positive h⟩)
  refine ht.trans (congrArg R.canonical.χ ?_)
  rw [show spectralWeight l (R.coroot (entryWeight .linear i j)) = l i - l j from
    linear_coroot h l]
  have hs (a : Fin n) : (l ∘ Equiv.swap i j) a =
      l a - (l i - l j) * ((if i = a then 1 else 0) - (if j = a then 1 else 0)) := by
    by_cases hi : i = a
    · subst a
      simp [h.ne']
    by_cases hj : j = a
    · subst a
      simp [h.ne]
    simp [hi,hj,Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
  have he : entryWeight .linear i j = cartanCoordinate .linear i - cartanCoordinate .linear j :=
    rfl
  change spectralWeight l - (l i - l j) • entryWeight .linear i j = spectralWeight _
  simp only [spectralWeight,hs,sub_smul,mul_smul,ite_smul,one_smul,zero_smul,smul_sub,
    smul_ite,smul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,he]

theorem charAt_permutation (σ : Equiv.Perm (Fin n)) (l : Fin n → ℂ) :
    charAt l = charAt (l ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing l with
  | one => rfl
  | swap_mul σ i j hij ih =>
    refine Eq.trans (b := charAt (l ∘ Equiv.swap i j)) ?_ (ih _)
    rcases lt_or_gt_of_ne hij with h|h
    · exact character_swap h l
    rw [Equiv.swap_comm]
    exact character_swap h l

end BMSZ.AC.TypeA
