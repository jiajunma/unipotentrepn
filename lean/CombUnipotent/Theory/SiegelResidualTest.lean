import CombUnipotent.Theory.SiegelResidualZero

/-! # Opposite Gaussian sections test the individual lower maps -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
variable {L : Sections R} (B : Dual P L) (r : Lower xs)

theorem conjugate (y : L.X) :
    ∃ x, ∀ a, (chart P).compact x a = conj (B.compact y a) := by
  have hx : Star.star (B.compact y) ∈ Set.range (chart P).compact := by
    obtain ⟨hf,he⟩ := (B.full _).mp (Set.mem_range_self y)
    refine ((chart P).full _).mpr ⟨Extension.conjugate_set _ hf,fun p a ↦ ?_⟩
    change conj (B.compact y (p.val*a)) = _ * conj (B.compact y a)
    rw [he,GoodIntegral.Directional.compact_reciprocal (P.natural _).continuous,
      map_mul,starRingEnd_self_apply]
  obtain ⟨x,hx⟩ := hx
  exact ⟨x,fun a ↦ DFunLike.congr_fun hx a⟩

theorem lower_test (e : Image P Z B r) :
    ∃ (x : (factor P).X) (c : ℂ), (∀ a, (chart P).compact x a = (lower Z r a)⁻¹ * c) ∧
      integral P Z B r e (gamma Z r) x ≠ 0 := by
  obtain ⟨x,hx⟩ := conjugate P B (e.map (gamma Z r))
  let t := B.compact (e.map (gamma Z r)) 1
  have hc (a) : (chart P).compact x a = (lower Z r a)⁻¹ * conj t := by
    rw [hx,e.coefficient,map_mul]
    congr 1
    apply mul_left_cancel₀ (SiegelFourier.nonzero (lower Z r) a)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,lower_unit,
      mul_inv_cancel₀ (SiegelFourier.nonzero (lower Z r) a)]
    norm_num
  refine ⟨x,conj t,hc,?_⟩
  have he (a) : (chart P).compact x a * B.compact (e.map (gamma Z r)) a = conj t * t := by
    rw [hc,e.coefficient]
    change _ * _ * (_ * t) = _
    rw [mul_mul_mul_comm,inv_mul_cancel₀ (SiegelFourier.nonzero (lower Z r) a),one_mul]
  rw [integral_apply]
  simp_rw [he,integral_const]
  have hm : R.dk.real Set.univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos R.dk Set.univ_nonempty).ne'
      (measure_ne_top _ _)).ne'
  exact smul_ne_zero hm (mul_ne_zero (by simpa [t] using e.detects) e.detects)

end BMSZ.Theory.SiegelResidual
