import CombUnipotent.Theory.SiegelTranslateOrbit

/-! # The component character is the graph determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelTranslate
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

variable (E : SiegelWitt.Basis u Q)

variable (a k : R.native.K)

theorem sharp_det (Q : Form ι b) (Y : Matrix ι ι ℂ) : (Q.sharp Y).det = Y.det := by
  have h := congrArg Matrix.det Q.left
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [Q.value,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm,h,one_mul]

theorem isometry_det {Y : Matrix ι ι ℂ} (h : Isometry Q Y) : Y.det * Y.det = 1 := by
  have ht := congrArg Matrix.det h.unitary
  rw [Matrix.det_mul,Matrix.det_one,← h.compatible,sharp_det] at ht
  exact ht

theorem det_graph : (E.Z k).det = (positive E k).det * (negative E k).det := by
  change (positive E k * (negative E k)ᴴ).det = _
  rw [Matrix.det_mul,← (E.down k).compatible,sharp_det]

theorem ambient :
    ((rep R k.val⁻¹).val.toLinearMap).det = (positive E k).det * (negative E k).det := by
  let f := (positive E k).mulVecLin.prodMap (negative E k).mulVecLin
  have he : (rep R k.val⁻¹).val.toLinearMap =
      (SiegelRotation.split E).symm.toLinearMap.comp (f.comp (SiegelRotation.split E).toLinearMap) := by
    apply LinearMap.ext
    intro v
    apply (SiegelRotation.split E).injective
    change _ = (SiegelRotation.split E) ((SiegelRotation.split E).symm _)
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext (top E k v) (bottom E k v)
  rw [he]
  refine (LinearMap.det_conj f (SiegelRotation.split E).symm).trans ?_
  simp only [f,LinearMap.det_prodMap,Matrix.det_mulVecLin]

theorem component : determinant R k = (E.Z k).det := by
  rw [det_graph,← ambient]
  change _ = determinant R k⁻¹
  apply mul_right_cancel₀ (show determinant R k ≠ 0 from left_ne_zero_of_mul_eq_one (by rw [← sq,determinant_square]))
  rw [← sq,determinant_square,← map_mul,inv_mul_cancel,map_one]

theorem kernel : determinant R k = 1 ↔ (positive E k).det = (negative E k).det := by
  rw [component E k,det_graph]
  have he := isometry_det (E.down k)
  exact ⟨fun h ↦ left_inv_eq_right_inv h he,fun h ↦ by rw [h]; exact he⟩

end BMSZ.Theory.SiegelTranslate
