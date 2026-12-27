import CombUnipotent.Analysis.SharpPair

/-! # Optimality in the reverse order of integration -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

variable (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual)
open ActualMargins

def reverseSlice (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (x : A.G) (g : S.G) := B.vacuum (g,x) * C.vacuum (1,g)

def reverseAbsolute (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (x : A.G) := ∫ g, ‖reverseSlice B C x g‖ ∂S.dg

def reverseAverage (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (x : A.G) := ∫ g, reverseSlice B C x g ∂S.dg

def reverseOrder (S A U : Signature) :=
  (S.dim : ℝ) - A.kind.nu A.dim - loss S.kind.delta (second S A U)

variable {μ η : ℝ} {φ f : A.G → ℂ} (hi : ∀ x, Integrable (reverseSlice B C x) S.dg)
  (hf : ∀ x, reverseAbsolute B C x ≤ ‖f x‖) (hu : Upper A η f)

include hi hf hu Q hU

theorem test_reverse (hφ : Measurable φ) (hp : Upper A μ φ) (hw : 0 < μ + η) :
    Integrable (integrand B φ (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) := by
  have := A.σfinite
  have := S.σfinite
  have ht := (integrand_measurable B hφ (Last.vacuum Q hU).meas).stronglyMeasurable
  apply (integrable_prod_iff' ht.aestronglyMeasurable).mpr
  constructor
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa only [integrand,reverseSlice,mul_right_comm _ (φ x)] using (hi x).mul_const (φ x)
  apply hp.pair hu hw ht.norm.integral_prod_left'.aestronglyMeasurable
  intro x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _))
  unfold reverseAbsolute reverseSlice integrand
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
    simp only [norm_mul]
    ring))

include P h in
theorem reverse_optimal (hs : 0 < S.sig.rank) (ht : 0 < A.sig.rank) :
    η ≤ reverseOrder S.sig A.sig U.sig := by
  by_contra! hη
  let e := reverseOrder S.sig A.sig U.sig
  have hI := test_reverse Q hU hi hf hu (weight_measurable A (-e))
    (weight_bounds A (-e)).1 (by unfold e; linarith)
  have hm := joint_necessary P h (weight_bounds A (-e)).2 (Last.vacuum Q hU) hI
  obtain ⟨hd,_,hj⟩ := (both hs ht).mp hm
  have he : loss S.sig.kind.delta (second S.sig A.sig U.sig) < first S.sig A.sig (-e) :=
    max_lt (sub_lt_iff_lt_add.mpr hj) hd
  unfold e reverseOrder first at he
  linarith

end BMSZ.Analysis.Sharp
