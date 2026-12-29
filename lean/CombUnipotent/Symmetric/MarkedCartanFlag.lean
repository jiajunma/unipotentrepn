import CombUnipotent.Symmetric.MarkedPositiveRoots
import CombUnipotent.Symmetric.MarkedReductive
import CombUnipotent.Annihilator.HighestWeight

/-! # The type A Cartan and positive roots in the bundled Lie data of Counting -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV

attribute [local instance 100] LieRing.ofAssociativeRing

def endData (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    LieData where
  L := End ℂ V

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : Equiv.Perm (Fin n))

def flag : Flag (endData V) where
  reductive := endomorphism_reductive
  b := triangular B a
  solvable := triangular_solvable B a
  maximal := (triangular_borel B a).2
  h := diagonalLie B
  cartan := diagonal_isCartan B
  le := diagonal_le B a
  pr := projection B a
  fixes := projection_fixes B a
  bracket := projection_bracket B a

theorem flag_hasRoot (α : Dual ℂ (diagonalLie B)) (f : End ℂ V) :
    (flag B a).HasRoot α f ↔ RootVector B α f := Iff.rfl

theorem flag_positive (α : Dual ℂ (diagonalLie B)) :
    (flag B a).Positive α ↔ Positive B a α := Iff.rfl

def roots : (flag B a).Roots where
  positive := positives B a
  complete := positives_complete B a
  coroot := corootMap B
  pair := by
    intro α h
    obtain ⟨i, j, he, rfl⟩ := (positive_iff B a _).mp ((positives_complete B a _).mp h)
    rw [corootMap_root]
    exact root_pair B i j (fun h ↦ he.ne (congrArg a h))
  root_pair := by
    intro α h
    obtain ⟨i, j, _, rfl⟩ := (positive_iff B a _).mp ((positives_complete B a _).mp h)
    refine ⟨matrixUnit B i j, matrixUnit B j i, matrixUnit_root B i j, ?_, ?_⟩
    · change RootVector B (-root B i j) _
      rw [root_neg]
      exact matrixUnit_root B j i
    · change ⁅matrixUnit B i j, matrixUnit B j i⁆ = (corootMap B (root B i j)).val
      rw [corootMap_root, dualRoot_bracket]

theorem roots_mem (i j : Fin n) :
    root B i j ∈ (roots B a).positive ↔ a i < a j :=
  (positives_complete B a _).trans (positive_root_iff B a i j)

theorem roots_coroot (i j : Fin n) :
    (roots B a).coroot (root B i j) = dualRoot B i j := corootMap_root B i j

end BMSZ.Counting.Symmetric.Marked.Cartan
