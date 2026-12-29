import CombUnipotent.AC.Annihilator
import CombUnipotent.Analysis.IntegralCycleReflectionVacuum
import CombUnipotent.Analysis.IntegralLeviRational
import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Lifting an infinitesimal compact direction through the sheets

Use the Cayley curve on the projected matrix group. On a split
sheet the vacuum is polynomial and therefore continuous. On two
sheets we can change each representative by the central element
to select the square root equal to one at the origin. The resulting
derivative includes the full signed exponent of the vacuum square.
-/

noncomputable section
namespace BMSZ.AC
open Analysis.SectionTen.Moment Module ClassicalSpace ClassicalSpace.PolarOrbit
open ClassicalSpace.PolarOrbit.Infinitesimal
open Filter
open scoped Topology Classical

variable {V W G H : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {Q : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G Q} {t : Cover H P}

theorem curve_entry {p : Module.End ℂ W} {k : ℂ → H} (h : Curve t 0 p k)
    (L : Coordinate W) :
    HasDerivAt (fun z ↦ L (t.rep (k z)).toLinearMap) (L p) 0 := by
  let b := finBasis ℂ W
  let F (i) := L.comp (LinearMap.smulRightₗ (b.coord i))
  have he (T : Module.End ℂ W) : L T = ∑ i, F i (T (b i)) := by
    conv => lhs; rw [Cycle.expand T,map_sum]
    rfl
  simp_rw [he]
  exact HasDerivAt.fun_sum fun i _ ↦ h.velocity (b i) (F i)

theorem curve_polynomial {p : Module.End ℂ W} {k : ℂ → H} (h : Curve t 0 p k)
    (r : Poly W) : ContinuousAt (fun z ↦ ev (t.rep (k z)).toLinearMap r) 0 := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp only [ev,MvPolynomial.eval_C]
    exact continuousAt_const
  | add u v hu hv => simp only [map_add]; exact hu.add hv
  | mul_X u i hu =>
    simp only [ev,map_mul,MvPolynomial.eval_X]
    exact hu.mul (curve_entry h i).continuousAt

theorem Sheet.curve_root (hs : Sheet t) {p : Module.End ℂ W} {k : ℂ → H}
    (h : Curve t 0 p k) :
    ∃ c : ℂ → H, Curve t 0 p c ∧
      (fun z ↦ t.vacuum (c z)) =ᶠ[𝓝 0] fun z ↦ Complex.sqrt (t.vacuum (k z) ^ 2) := by
  rcases hs with ⟨r,hr⟩ | ⟨d,hd,hχ,-⟩
  · refine ⟨k,h,?_⟩
    have hc : ContinuousAt (fun z ↦ t.vacuum (k z)) 0 := by
      simp_rw [← hr]
      exact curve_polynomial h r
    have hp : 0 < (t.vacuum (k 0)).re := by rw [h.origin,map_one,Complex.one_re]; exact one_pos
    filter_upwards [hc.re.eventually (lt_mem_nhds hp)] with z hz
    exact (Complex.sq_cpow_two_inv hz).symm
  let w (z) := Complex.sqrt (t.vacuum (k z) ^ 2)
  let c (z) := if t.vacuum (k z) = w z then k z else d * k z
  have he (z) : t.rep (c z) = t.rep (k z) := by
    dsimp [c]
    split
    · rfl
    rw [map_mul,hd,one_mul]
  refine ⟨c,⟨by simp [c,w,h.origin],?_,?_⟩,Eventually.of_forall fun z ↦ ?_⟩
  · intro z
    rw [he]
    exact h.central z
  · intro v L
    simp_rw [he]
    exact h.velocity v L
  change t.vacuum (c z) = w z
  have hw : w z ^ 2 = t.vacuum (k z) ^ 2 := by simp [w,Complex.sqrt]
  dsimp [c]
  split
  · assumption
  next hn =>
    rw [map_mul,hχ,neg_one_mul]
    exact ((sq_eq_sq_iff_eq_or_eq_neg.mp hw).resolve_left (Ne.symm hn)).symm

omit [FiniteDimensional ℂ V] in
theorem ClassicalCover.vacuum_curve (ht : ClassicalCover t)
    (h : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (A : P.k) :
    ∃ c : ℂ → H, Curve t 0 A.val c ∧ UnitDerivative (fun z ↦ t.vacuum (c z))
      ((((Q.gradingSignature.2 : ℂ) - Q.gradingSignature.1) *
        LinearMap.trace ℂ _ (P.positiveAction A)) / 2) := by
  have hp : A.val ∈ central P 0 := mem_central.mpr ⟨A.prop,Commute.zero_right _⟩
  obtain ⟨k,hk⟩ := curve_exists t hp
  obtain ⟨c,hc,he⟩ := ht.sheets.curve_root hk
  have hd := (hk.grade hp 1).intPow ((Q.gradingSignature.2 : ℤ) - Q.gradingSignature.1)
  have ha := (stable_grade A.prop 1).trace
  have htr : tr A.val (Module.End.eigenspace P.S 1) =
      LinearMap.trace ℂ _ (P.positiveAction A) := ha
  let f (z) := t.vacuum (k z)^2
  have hf : UnitDerivative f (((Q.gradingSignature.2 : ℂ) - Q.gradingSignature.1) *
      LinearMap.trace ℂ _ (P.positiveAction A)) := by
    simpa only [f,h.2,Int.cast_sub,Int.cast_natCast,htr] using hd
  refine ⟨c,hc,by rw [hc.origin,map_one],?_⟩
  have hu : f 0 ∈ Complex.slitPlane := by rw [hf.unit]; simp
  have hh := (Complex.hasDerivAt_sqrt hu).comp 0 hf.derivative
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [hf.unit,Complex.one_cpow,one_div,inv_mul_eq_div] at hh
  exact hh

end BMSZ.AC
