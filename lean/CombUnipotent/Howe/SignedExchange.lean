import CombUnipotent.Howe.SignedSingle
import CombUnipotent.Howe.CenterTriangle
import CombUnipotent.Theory.JAMSAdjointImage

/-! # Swapping the two middle coordinate lines of the orthogonal flag -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open BMSZ.Howe.CenterIndex

def switchMatrix (i : Fin n) : Mat n :=
  Matrix.of fun a b ↦ if switch i a = b then 1 else 0

theorem switchMatrix_left (i a b : Fin n) (X : Mat n) :
    (switchMatrix i * X) a b = X (switch i a) b := by
  simp [Matrix.mul_apply,switchMatrix,ite_mul]

theorem switchMatrix_right (i a b : Fin n) (X : Mat n) :
    (X * switchMatrix i) a b = X a (switch i b) := by
  have h (c : Fin n) : switch i c = b ↔ c = switch i b := by
    constructor <;> intro e
    · rw [← e,switch_twice]
    rw [e,switch_twice]
  simp [Matrix.mul_apply,switchMatrix,h,mul_ite]

theorem switchMatrix_square (i : Fin n) : switchMatrix i * switchMatrix i = 1 := by
  ext a b
  rw [switchMatrix_left]
  simp [switchMatrix,switch_twice,Matrix.one_apply]

theorem switchMatrix_transpose (i : Fin n) : (switchMatrix i)ᵀ = switchMatrix i := by
  ext a b
  have h : switch i b = a ↔ switch i a = b := by
    constructor <;> intro e <;> rw [← e,switch_twice]
  simp [switchMatrix,h]

def switchGroup (i : Fin n) : Family.orthogonal.fullGroup n :=
  ⟨⟨switchMatrix i,switchMatrix i,switchMatrix_square i,switchMatrix_square i⟩,by
    change (switchMatrix i)ᵀ * Family.orthogonal.gram n * switchMatrix i = _
    ext a b
    rw [switchMatrix_transpose,switchMatrix_right,switchMatrix_left,gram_entry,gram_entry,
      orthogonal_sign,orthogonal_sign,← switch_rev]
    simp only [(switch i).injective.eq_iff]⟩

theorem switchGroup_entry (i a b : Fin n) (x : Family.orthogonal.Lie n) :
    (onLie (switchGroup i) x).val a b = x.val (switch i a) (switch i b) := by
  change (switchMatrix i * x.val * switchMatrix i) a b = _
  rw [switchMatrix_right,switchMatrix_left]

theorem switchGroup_upper (hn : Even n) {i : Fin n} (hi : i.val + 1 = n/2)
    (x : matrixUpper .orthogonal n) : onLie (switchGroup i) x.val ∈ matrixUpper .orthogonal n := by
  rw [upper_iff_entries]
  intro a b h
  rw [switchGroup_entry]
  rcases switch_order i hn hi b a h.le with he|rfl
  · exact (upper_iff_entries _).mp x.prop _ _
      (lt_of_le_of_ne he ((switch i).injective.ne h.ne))
  rw [switch_rev]
  simpa only [Fin.rev_rev] using orthogonal_antidiag_zero x.val (switch i b).rev

end BMSZ.Theory.Paper.JAMS.Family
