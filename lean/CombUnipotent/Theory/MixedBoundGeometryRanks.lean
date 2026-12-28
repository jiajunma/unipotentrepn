import CombUnipotent.Theory.MixedBoundGeometrySize

/-! # Comparison of nilpotent orbit dimensions in the defining representation -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


/-- Twice the orbit dimension in the classical formula. -/
def dimension (S : Stage) (ys : DualPart) : ℤ :=
  2 * (finrank ℂ S.space.g : ℤ) - cost (orthogonal S.sig.kind) ys

variable {x : End ℂ S.V} {ys : DualPart}

theorem bounded_columns (h : Below x u.orbit) : ∃ ys, HasColumns x ys := by
  have h₀ := h u.orbit.length
  rw [List.drop_length,List.sum_nil,Nat.le_zero] at h₀
  have hz : x ^ u.orbit.length = 0 := LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp h₀)
  exact ⟨_,nilpotent_columns hz⟩

theorem compare (ho : DualOrbit S.rows (root S.sig.kind))
    (hy : HasColumns x ys) (h : Below x u.orbit) :
    dimension S ys ≤ dimension S u.orbit := by
  apply sub_le_sub_left
  exact dominates _ (YoungDiagram.colLens_sorted _) (fun i ↦ (hy i).symm.le.trans (h i))
    (hy.size.trans (target_size u ho).symm)

theorem exact_shape (ho : DualOrbit S.rows (root S.sig.kind))
    (hg : x ∈ S.space.g) (hy : HasColumns x ys) (h : Below x u.orbit)
    (he : dimension S u.orbit ≤ dimension S ys) : HasColumns x u.orbit := by
  have hy' := hy.partition hg (FamilyBounds.kind S.toClassicalGroup).2
  have hc := rigid (YoungDiagram.colLens_sorted _) (fun i ↦ (hy i).symm.le.trans (h i))
    (hy.size.trans (target_size u ho).symm) hy'.even (target_even u)
    ((sub_le_sub_iff_left _).mp he)
  exact fun i ↦ (hy i).trans (hc i)

end BMSZ.Theory.MixedBound
