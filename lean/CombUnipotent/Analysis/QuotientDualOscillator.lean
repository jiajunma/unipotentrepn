import CombUnipotent.Analysis.QuotientDualTensor

/-! # Two restrictions from a single pure tensor action formula -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.TensorIdentification
open MeasureTheory

variable {l m n : ℕ} {G K H L : Type*}
  [Group G] [Group K] [Group H] [Group L] [TopologicalSpace G]
  [TopologicalSpace K] [TopologicalSpace H] [TopologicalSpace L]
  (e : Product l m ≃L[ℂ] Model n)
  (A : Oscillator (L × H) n) (B : Oscillator (H × G) l) (C : Oscillator (K × H) m)
  (j : G →* L) (ι : K →* L)

def coeff (z : L × H) : Pairing (Product l m) (Product l m) :=
  (((A.coeff z).comp e.toLinearEquiv.toLinearMap).flip.comp
    (dual e).toLinearEquiv.toLinearMap).flip

theorem coeff_apply (z x y) : coeff e A z x y = A.coeff z (e x) (dual e y) := rfl

theorem continuous (x y) : Continuous fun z ↦ coeff e A z x y :=
  A.coeff_continuous (e x) (dual e y)

def move : Move (coeff e A) (j 1) where
  left k := e.symm.toContinuousLinearMap.comp ((A.move.left k).comp e.toContinuousLinearMap)
  right k := (dual e).symm.toContinuousLinearMap.comp
    ((A.move.right k).comp (dual e).toContinuousLinearMap)
  first k h x y := by
    simp only [coeff_apply,map_one,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact A.move.first k h _ _
  second k h x y := by
    simp only [coeff_apply,map_one,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact A.move.second k h _ _

omit [TopologicalSpace G] in
theorem laws : (move e A j).Laws where
  one x := by simp [move,A.move_laws.one]
  mul g h x := by simp [move,A.move_laws.mul]

def chart {K' : Type*} [TopologicalSpace K'] {c z z' : ℕ} {a b : ℕ}
    {t : L × H → Coord a} {r : L × H → Coord b}
    (D : Oscillator.CartanFrames K' A c z z' t r) :
    OscillatorChart K' n (coeff e A) c (2*c*a+z : ℕ) (2*c*b+z' : ℕ) t r where
  op := D.chart.op
  cont := D.chart.cont
  u := D.chart.u.comp (e.toContinuousLinearMap.restrictScalars ℝ)
  v := D.chart.v.comp ((dual e).toContinuousLinearMap.restrictScalars ℝ)
  model h y v := D.chart.model h (e y) (dual e v)

/-- The smooth tensor theorem and the restriction of the oscillator action
to the two commuting subgroups, with the scalar normalization on pure vectors. -/
structure Splits : Prop where
  norm : ∀ x y, ‖wave (e (pureTensor x y))‖ = ‖wave x‖ * ‖wave y‖
  act : ∀ g k h x y, (A.atPoint (j g * ι k,h)).op (e (pureTensor x y)) =
    e (pureTensor ((B.atPoint (h,g)).op x) ((C.atPoint (k,h)).op y))

variable {e A B C j ι} (S : Splits e A B C j ι)

include S in
theorem Splits.mixed (g k h x y u v) :
    coeff e A (j g * ι k,h) (pureTensor x y) (pureTensor u v) =
      B.coeff (h,g) x u * C.coeff (k,h) y v := by
  simp only [coeff_apply,Oscillator.coeff,Implementer.coeff_apply,bar_dual,flip_pure,S.act]
  exact product_pairing e S.norm _ _ _ _

include S in
theorem Splits.first :
    DirectSumModel (coeff e A) B.coeff (fun h ↦ C.coeff (1,h)) j := by
  intro g h x y u v
  simpa only [map_one,mul_one] using S.mixed g 1 h x y u v

include S in
theorem Splits.second :
    SecondRestriction ι (coeff e A) B.coeff (C.move.target C.move_laws) 1 := by
  intro k h x y u v
  change coeff e A (ι k,h) (pureTensor x y) (pureTensor u v) =
    B.coeff (h,1) x u * C.coeff (1,h) (C.move.left k y) v
  rw [← C.move.first]
  simpa only [map_one,one_mul] using S.mixed 1 k h x y u v

end BMSZ.Analysis.Heisenberg.TensorIdentification
