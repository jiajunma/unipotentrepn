import CombUnipotent.Theory.WavefrontGermContext
import CombUnipotent.Theory.WavefrontColumnLocal

/-! # The amplitude is a test and ordinary local integrability applies on each compact set -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}
  {A : Tests C p.source} {B : Tests C p.target} {hp : Isotropic C P}
  {ν : Measure (Vertical C P)} {S : Set L} {s : Kind} {ys : DualPart}

theorem test_at_zero (V : Type) [AddCommGroup V] [Module ℂ V] :
    ∃ φ : SchwartzMap (Chart V) ℂ, φ 0 = 1 := by
  let b : ContDiffBump (0 : Chart V) := ⟨1,2,one_pos,one_lt_two⟩
  have h : HasCompactSupport (fun x ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  refine ⟨h.toSchwartzMap ((Complex.ofRealCLM.contDiff).comp b.contDiff),?_⟩
  change (b 0 : ℂ) = 1
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),Complex.ofReal_one]

theorem Tests.amplitude {X : CharacterSpace G} (A : Tests C X) : A.amp ∈ X.test := by
  obtain ⟨φ,hφ⟩ := test_at_zero V
  simpa only [inv_zero,zero_smul,hφ,mul_one] using A.mem φ 0

theorem regular_on_compact [TopologicalSpace L] [MeasurableSpace L] [OpensMeasurableSpace L]
    [T2Space L] {μ : Measure L} {D : CharacterSpace L} {π : Action L}
    (hr : Column.Regular μ D π) (hS : IsCompact S) {T : Set L} (ht : T ⊆ S) :
    Regular D π T := by
  obtain ⟨Θ,hΘ,h⟩ := hr
  refine ⟨inferInstance,μ,S.indicator Θ,
    (integrable_indicator_iff hS.measurableSet).mpr (hΘ.integrableOn_isCompact hS),?_⟩
  intro f hf
  rw [(h f).2]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change f.val x * Θ x = f.val x * S.indicator Θ x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
  have h₀ : f.val x = 0 := by by_contra hn; exact hx (ht (hf hn))
  rw [h₀,zero_mul,zero_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
