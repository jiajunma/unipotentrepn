import CombUnipotent.Analysis.OpenCellCompactIwasawaQuotient

/-! # Equivariant lifts of translations through a Borel section -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
namespace Iwasawa
variable (R : Flag P p i δ) {s : Ω → K} (hs : ∀ x, p (i (s x)) = x)

def residual (p : J → Ω) (i : K →* J) (s : Ω → K) (k : K) : K :=
  k * (s (p (i k)))⁻¹

def move (p : J → Ω) (i : K →* J) (s : Ω → K) (g : J) (k : K) : K :=
  residual p i s k * s (p (i k * g))

include R hs

omit [MeasurableSpace K] in
theorem residual_mem (k : K) : i (residual p i s k) ∈ P := by
  rw [residual,map_mul,map_inv]
  exact (R.quotient _ _).mp (hs _).symm

omit [MeasurableSpace K] in
theorem move_projection (g : J) (k : K) :
    p (i (move p i s g k)) = p (i k * g) := by
  rw [move,map_mul,R.left (residual_mem R hs _),hs]

omit hs [MeasurableSpace K] in
theorem residual_mul {l : K} (hl : i l ∈ P) (k : K) :
    residual p i s (l*k) = l * residual p i s k := by
  rw [residual,map_mul,R.left hl,residual,mul_assoc]

omit hs [MeasurableSpace K] in
theorem move_mul {l : K} (hl : i l ∈ P) (g : J) (k : K) :
    move p i s g (l*k) = l * move p i s g k := by
  rw [move,residual_mul R hl,map_mul,mul_assoc (i l),R.left hl,mul_assoc,move]

omit hs [MeasurableSpace K] in
theorem invariant {l : K} (hl : i l ∈ P) (g : J) (k : K) :
    δ (i (l*k)*g) = δ (i k*g) := by
  rw [map_mul,mul_assoc,R.covariant _ hl,R.one,one_mul]

omit [MeasurableSpace K] in
theorem move_comp (g h : J) (k : K) :
    move p i s h (move p i s g k) = move p i s (g*h) k := by
  have e : p (i (move p i s g k)*h) = p (i k*(g*h)) := by
    rw [← mul_assoc,R.quotient,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact (R.quotient _ _).mp (move_projection R hs g k)
  rw [move,e,residual,move_projection R hs,move,mul_inv_cancel_right,move]

omit R hs [MeasurableSpace K] [TopologicalSpace K] [TopologicalSpace J]
  [TopologicalSpace Ω] in
theorem move_one (k : K) : move p i s 1 k = k := by
  rw [move,mul_one,residual,inv_mul_cancel_right]

variable [BorelSpace K] [SecondCountableTopology K] [IsTopologicalGroup K]
  [MeasurableSpace Ω] [BorelSpace Ω] [IsTopologicalGroup J]

omit hs [IsTopologicalGroup J] in
theorem residual_meas (h : Measurable s) : Measurable (residual p i s) :=
  measurable_id.mul (h.comp (R.projection.comp R.compact).measurable).inv

omit hs in
theorem move_meas (h : Measurable s) (g : J) : Measurable (move p i s g) :=
  (residual_meas R h).mul (h.comp (R.projection.comp (R.compact.mul continuous_const)).measurable)

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
