import CombUnipotent.Theory.SiegelRankOneEntry

/-! # Lifting fixed vectors through the actual oscillator quotient -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : ClassicalGroup.Family A U R s xs q}
open MeasureTheory UniformSpace
attribute [local instance] full_t2 dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {X Y : Type} [TopologicalSpace Y] [AddCommGroup Y] [Module ℂ Y]
  [PolynormableSpace ℂ Y] [T2Space Y]

theorem constant_zero {x : Y}
    (hv : Frechet.Represents R.dk (fun _ : R.native.K ↦ x) 0) : x = 0 := by
  have hm : R.dk.real Set.univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_pos R.dk Set.univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have hz : Frechet.Represents R.dk (fun _ : R.native.K ↦ x)
      ((R.dk.real Set.univ : ℂ) • x) := by
    intro φ
    exact ⟨integrable_const _,by rw [integral_const,map_smul,Complex.real_smul]; rfl⟩
  exact (smul_eq_zero.mp (hz.unique hv)).resolve_left (Complex.ofReal_ne_zero.mpr hm)

variable [UniformSpace X] [AddCommGroup X] [Module ℂ X] [IsUniformAddGroup X]
  [FirstCountableTopology X] [CompleteSpace X] [PolynormableSpace ℂ X] [T2Space X]

theorem fixed_mean (T : R.native.K → X →L[ℂ] X)
    (hc : ∀ x, Continuous fun k ↦ T k x) (hm : ∀ a b x, T a (T b x) = T (a*b) x)
    (x : X) : ∃ y, (∀ k, T k y = y) ∧ Frechet.Represents R.dk (fun k ↦ T k x) y := by
  have : (uniformity X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  have hz := Frechet.SummableIn.of_compact (μ := R.dk) (hc x) (HasCompactSupport.of_compactSpace _)
  refine ⟨hz.integral,fun k ↦ ?_,hz.represents⟩
  apply Frechet.Represents.unique _ hz.represents
  intro φ
  refine ⟨(hz.represents φ).1,?_⟩
  change φ.comp (T k) hz.integral = _
  rw [(hz.represents (φ.comp (T k))).2]
  simp_rw [ContinuousLinearMap.comp_apply,hm]
  exact integral_mul_left_eq_self (μ := R.dk) (fun b ↦ φ (T b x)) k

theorem descends (T : R.native.K → X →L[ℂ] X)
    (hc : ∀ x, Continuous fun k ↦ T k x) (hm : ∀ a b x, T a (T b x) = T (a*b) x)
    (hn : ∀ y, (∀ k, T k y = y) → y = 0) (p : X →L[ℂ] Y) {z : Y}
    (x : X) (hx : ∀ a, p (T a x) = z) : z = 0 := by
  obtain ⟨y,hy,hr⟩ := fixed_mean T hc hm x
  apply constant_zero (R := R)
  intro φ
  simpa only [ContinuousLinearMap.comp_apply,hx,hn y hy,map_zero] using hr (φ.comp p)

def SphericalFree (F : ClassicalGroup.Family A U R s xs q) (i : Cases s xs) : Prop :=
  ∀ x : Model (F.n i), (∀ k : R.native.K, ((F.d i).ambient.atPoint (k.val,1)).op x = x) → x = 0

theorem noFixed (ht : Plain F) (i : Cases s xs) (hn : SphericalFree F i) : NoFixed F i := by
  let O := (F.d i).ambient
  let T := fun k : R.native.K ↦ (O.atPoint (k.val,1)).op.toContinuousLinearMap
  let p := StarExact.proj (Symplectic.source O)
  intro z hz
  obtain ⟨x,hx⟩ := (relations (Symplectic.source O)).mkQ_surjective z
  refine descends T (fun y ↦ (O.strong y).comp (continuous_subtypeVal.prodMk continuous_const))
    ?_ hn p x ?_
  · intro a b y
    change (O.atPoint (a.val,1)).op ((O.atPoint (b.val,1)).op y) =
      (O.atPoint (a.val*b.val,1)).op y
    rw [← O.mul]
    simp
  · intro a
    specialize hz a
    rw [action i ht,← hx] at hz
    exact ((residual_mk (commutes O) a.val x).symm.trans hz).trans hx

end BMSZ.Theory.SiegelRankOne
