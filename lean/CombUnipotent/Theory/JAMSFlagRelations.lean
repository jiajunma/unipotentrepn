import CombUnipotent.Theory.JAMSMatrixFlag

/-! # The actual Borel and its highest weight relations in coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

theorem flag_upper_iff {f : Family} {n : ℕ} (x : f.Lie n) :
    x ∈ (matrixFlag f n).b ↔ ∀ i j, j < i → x.val i j = 0 := by exact upper_iff_entries x

theorem projected_weight {f : Family} {n : ℕ} (l : List ℤ) (x : matrixUpper f n) :
    Family.weight l (upperProjection f n x).val = Family.weight l x.val := by
  simp only [Family.weight, upperProjection_diag]

theorem relation_range {f : Family} {n : ℕ} (l : List ℤ) (μ : (matrixFlag f n).Weight) (hμ : ∀ x :
    matrixUpper f n, μ (upperProjection f n x) = Family.weight l x.val) :
    Set.range (upperRelation μ) = {a | ∃ x : f.Lie n, (∀ i j, j < i → x.val i j = 0) ∧ a = ι ℂ x
      - algebraMap ℂ (f.U n) (Family.weight l x)} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, (upper_iff_entries _).mp x.property, ?_⟩
    unfold upperRelation
    rw [hμ x]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, (upper_iff_entries _).mpr hy⟩, ?_⟩
    unfold upperRelation
    rw [hμ]

theorem matrix_root_relations {f : Family} {n : ℕ} (R : (matrixFlag f n).Roots) (ν : (matrixFlag f
    n).Weight) :
    R.relations ν = Submodule.span (f.U n) (Set.range (upperRelation (ν - R.rho))) := by
  rfl

end BMSZ.Theory.Paper.JAMS.Family
