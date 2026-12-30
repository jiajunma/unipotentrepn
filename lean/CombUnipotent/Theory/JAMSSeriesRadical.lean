import CombUnipotent.Theory.JAMSCompactSeries
import CombUnipotent.Unitary.Whittaker

/-! # Polarization, simplicity and the invariant metric -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem series_conjugated_pair {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X
    : Action G} {B : Positive.Form X.V} (hf : FixedOnLines X B) (c : ℝ → G) (hc :
    OpenCell.Compact.Direction c) (g : G) (t : ℝ) (x y : X.V) :
    B (X.act g (X.act (c t) x)) (X.act g (X.act (c t) y)) = B (X.act g x) (X.act g y) := by
  have hh := hf _ (conjugate_direction hc g) t (X.act g x) (X.act g y)
  have e (w : X.V) : X.act (g*c t*g⁻¹) (X.act g w) = X.act g (X.act (c t) w) := by
    have he : X.act (g*c t*g⁻¹) * X.act g = X.act g * X.act (c t) := by
      rw [← map_mul,← map_mul,mul_assoc,inv_mul_cancel,mul_one]
    exact congrArg (fun T : Module.End ℂ X.V ↦ T w) he
  rwa [e,e] at hh

theorem series_definite_unitary {G : Type} [Group G] {X : Action G} {B : Positive.Form X.V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (hc : Continuous fun p : X.V × X.V ↦ B p.1 p.2) (hf : ∀ (g :
    G) x y, B (X.act g x) (X.act g y) = B x y) (hd : ∀ x, x ≠ 0 → 0 < (B x x).re) :
    UnitaryLift.Unitarizable X := by
  let Q : BMSZ.Orbit.Hermitian X.V :=
    { B := fun x y ↦ B y x
      add := fun x y z ↦ map_add (B z) x y
      smul := fun a x y ↦ by simp only [map_smul, smul_eq_mul]
      herm := fun x y ↦ Positive.hermitian hp x y }
  refine ⟨Q, hc.comp (continuous_snd.prodMk continuous_fst), ?_, fun g x y ↦ hf g y x⟩
  intro x _ h
  change 0 < (1 : ℝ) * (B x x).re
  rw [one_mul]
  exact hd x h

theorem series_kernel_closed {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {B :
    Positive.Form V} (hp : ∀ x, Positive.Nonnegative (B x x)) (hc : Continuous fun z : V × V ↦ B
    z.1 z.2) :
    IsClosed (B.ker : Set V) := by
  have e : (B.ker : Set V) = {x : V | (B x x).re = 0} :=
    Set.ext fun x ↦ (Positive.null_iff hp x).symm
  rw [e]
  exact isClosed_eq (Complex.continuous_re.comp (hc.comp (continuous_id.prodMk continuous_id))) continuous_const

theorem series_kernel_stable {G : Type} [Group G] {X : Action G} {B : Positive.Form X.V} (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hf : ∀ (g : G) x y, B (X.act g x) (X.act g y) = B x y) :
    ∀ g v, v ∈ B.ker → X.act g v ∈ B.ker := by
  intro g v hv
  rw [← Positive.null_iff hp, hf]
  exact (Positive.null_iff hp v).mpr hv

theorem series_polar_complex {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (T :
    Module.End ℂ V) (ht : ∀ x y, (B (T x) (T y)).re = (B x y).re) (x y : V) :
    B (T x) (T y) = B x y := by
  apply Complex.ext (ht x y)
  have e := ht x (Complex.I • y)
  simpa [map_smul, smul_eq_mul, Complex.mul_re] using e

theorem series_polar_real {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀ x,
    Positive.Nonnegative (B x x)) (T : Module.End ℂ V) (ht : ∀ v, (B (T v) (T v)).re = (B v v).re)
    (x y : V) :
    (B (T x) (T y)).re = (B x y).re := by
  have he := ht (x + y)
  simp only [map_add, LinearMap.add_apply, Complex.add_re] at he
  have hr := congrArg Complex.re (Positive.hermitian hp x y)
  have hs := congrArg Complex.re (Positive.hermitian hp (T x) (T y))
  simp only [Complex.conj_re] at hr hs
  linarith only [he, hr, hs, ht x, ht y]

theorem series_product_pair {G : Type} [Group G] {X : Action G} {B : Positive.Form X.V} (g h : G)
    (hh : ∀ x y, B (X.act h x) (X.act h y) = B x y) (hk : ∀ x y, B (X.act (g*h) x) (X.act (g*h) y)
    = B x y) (x y : X.V) :
    B (X.act g x) (X.act g y) = B x y := by
  have hi (w : X.V) : X.act h (X.act h⁻¹ w) = w := by
    have e : X.act h * X.act h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact congrArg (fun T : Module.End ℂ X.V ↦ T w) e
  have e := (hk (X.act h⁻¹ x) (X.act h⁻¹ y)).trans (hh _ _).symm
  rw [map_mul] at e
  simp only [Module.End.mul_apply, hi] at e
  exact e

theorem series_average_right {K : Type} [Group K] [MeasurableSpace K] [MeasurableMul K] (μ :
    Measure K) [μ.IsMulRightInvariant] {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace
    V] (A : K →* (V →L[ℂ] V)) {B : Positive.Form V} (k : K) (x y : V) :
    meanPair μ Set.univ A B (A k x) (A k y) = meanPair μ Set.univ A B x y := by
  unfold meanPair
  rw [Measure.restrict_univ]
  have e := integral_mul_right_eq_self (μ := μ) (fun h : K ↦ B (A h x) (A h y)) k
  simp only [map_mul] at e
  exact e

theorem series_positive_simple {G : Type} [Group G] {X : Action G} {B : Positive.Form X.V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (hx : ∃ x, 0 < (B x x).re) (hs : X.Simple) (hc : IsClosed
    (B.ker : Set X.V)) (hf : ∀ g v, v ∈ B.ker → X.act g v ∈ B.ker) :
    ∀ x, x ≠ 0 → 0 < (B x x).re := by
  obtain ⟨v, hv⟩ := hx
  rcases hs.2 B.ker hc hf with he | he
  · intro x h
    apply lt_of_le_of_ne (hp x).1
    intro e
    have hm := (Positive.null_iff hp x).mp e.symm
    rw [he] at hm
    simp at hm
    exact h hm
  · have hm : v ∈ B.ker := by simp [he]
    exact (hv.ne' ((Positive.null_iff hp v).mpr hm)).elim

end BMSZ.Theory.Paper.JAMS
