import CombUnipotent.Theory.SiegelCharacterAverage
import CombUnipotent.Analysis.IntegralCycleFamilyChartNative

/-! # Every compact-invariant nonzero quotient has the same kernel -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L) (B' : ScalarSection u (reciprocal ψ) L')

open Closure UniformSpace
variable (hc : ∀ x : L.X, Continuous fun a ↦ L.τ (R.native.K.subtype a) x)

include hc in
theorem average_represents (x : L.X) :
    ∃ y : L.X, (∀ a, B.compact y a = average B x) ∧
      Frechet.Represents R.dk (fun a ↦ L.τ (R.native.K.subtype a) x) y := by
  have : (uniformity L.X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  have hz := Frechet.SummableIn.of_compact (μ := R.dk) (hc x) (HasCompactSupport.of_compactSpace _)
  refine ⟨hz.integral,fun a ↦ ?_,hz.represents⟩
  let e := (ContinuousMap.evalCLM ℂ a).comp B.compact
  have h (b : R.native.K) : e (L.τ (R.native.K.subtype b) x) = B.compact x (a*b) := by
    change B.compact (L.τ _ x) a = _
    rw [← B.translate _ a,← B.translate x (a*b),map_mul,map_mul]
    rfl
  change e hz.integral = _
  rw [(hz.represents e).2,average_apply]
  simp_rw [h]
  exact integral_mul_left_eq_self _ _

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [PolynormableSpace ℂ E] [T2Space E] (Q : L.X →L[ℂ] E)
  (ht : ∀ b x, Q (L.τ (R.native.K.subtype b) x) = Q x)

include hc ht in
theorem average_zero (x : L.X) (hx : average B x = 0) : Q x = 0 := by
  obtain ⟨y,hy,h⟩ := average_represents B hc x
  have e : y = 0 := by
    apply B.inj
    rw [map_zero]
    exact ContinuousMap.ext (fun a ↦ (hy a).trans hx)
  have hm : R.dk.real Set.univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_pos R.dk Set.univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have hz : Frechet.Represents R.dk (fun _ : R.native.K ↦ Q x)
      ((R.dk.real Set.univ : ℂ) • Q x) := by
    intro φ
    exact ⟨integrable_const _,by rw [integral_const,map_smul,Complex.real_smul]; rfl⟩
  have hu : Frechet.Represents R.dk (fun _ : R.native.K ↦ Q x) 0 := by
    intro φ
    simpa only [ContinuousLinearMap.comp_apply,e,map_zero,ht] using h (φ.comp Q)
  exact (smul_eq_zero.mp (hz.unique hu)).resolve_left (Complex.ofReal_ne_zero.mpr hm)


include hc ht in
theorem kernel {z : L.X} (hz : Q z ≠ 0) : Q.ker = (average B).ker := by
  ext x
  change Q x = 0 ↔ average B x = 0
  refine ⟨fun hx ↦ ?_,average_zero B hc Q ht x⟩
  have hv := average_zero B hc Q ht (average B x • z - average B z • x)
    (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,hx,smul_zero,sub_zero] at hv
  exact (smul_eq_zero.mp hv).resolve_right hz

end BMSZ.Theory.SiegelCharacter
