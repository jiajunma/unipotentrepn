import CombUnipotent.Howe.SignedCartan
import CombUnipotent.Theory.JAMSPositiveCoordinates
import CombUnipotent.Annihilator.CharacterInvariant

/-! # Reading an arbitrary normalized coroot by the trace of its bracket -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

theorem probe_trace (hc : classicalSize f n) (i : Fin n) (x : f.Lie n) :
    ((probe f i).val.val * x.val).trace = 2 * x.val i i := by
  change (Matrix.diagonal (slotProbe i) * x.val).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,slotProbe,
    sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [classical_diagonal_rev hc x]
  ring

theorem trace_bracket (H X Y : f.Lie n) :
    (H.val * (⁅X,Y⁆ : f.Lie n).val).trace = ((⁅H,X⁆ : f.Lie n).val * Y.val).trace := by
  change (H.val * (X.val * Y.val - Y.val * X.val)).trace =
    ((H.val * X.val - X.val * H.val) * Y.val).trace
  rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub,
    ← mul_assoc H.val X.val Y.val,← mul_assoc H.val Y.val X.val,
    Matrix.trace_mul_cycle H.val Y.val X.val]

theorem coroot_entries (hc : classicalSize f n) {α : Dual ℂ (matrixDiagonal f n)}
    (ha : α ∈ (matrixRoots f n).positive) :
    ∃ c : ℂ, ∀ i : Fin n,
      ((matrixRoots f n).coroot α).val.val i i = c * α (probe f i) := by
  obtain ⟨e,y,he,_,hb⟩ := ((matrixRoots f n).root_pair α ha)
  let X : f.Lie n := e
  let Y : f.Lie n := y
  refine ⟨(X.val * Y.val).trace / 2,fun i ↦ ?_⟩
  have h : ⁅(probe f i).val,X⁆ = α (probe f i) • X := he.2 _
  have g : ⁅X,Y⁆ = ((matrixRoots f n).coroot α).val := hb
  have a := trace_bracket (probe f i).val X Y
  rw [probe_trace hc,g,h] at a
  change _ = ((α (probe f i) • X.val) * Y.val).trace at a
  rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul] at a
  linear_combination (1/2:ℂ) * a

/-- A positive entry gives invariance under its reflection at every weight. -/
theorem slot_reflect (hc : classicalSize f n) {i j : Fin n}
    (hs : (i,j) ∈ classicalSlots f n) (μ : Dual ℂ (matrixDiagonal f n)) :
    (matrixRoots f n).canonical.χ μ =
      (matrixRoots f n).canonical.χ (μ - μ ((matrixRoots f n).coroot (entryWeight f i j)) •
        entryWeight f i j) :=
  (matrixRoots f n).character_invariant _ μ
    ((matrixRoots f n).reflection ⟨_,positive_of_slot hc hs⟩)

end BMSZ.Theory.Paper.JAMS.Family
