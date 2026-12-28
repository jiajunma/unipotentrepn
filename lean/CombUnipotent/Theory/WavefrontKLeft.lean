import CombUnipotent.Theory.WavefrontKTransitive

/-! # Local sections and left logarithmic derivatives on the compact quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {z : realRadical C P} {v : FlagVelocity C P} {u : realRadical C P → C.compactGroup}

theorem FlagVelocity.At.left (h : v.At u z) (k : C.compactGroup) :
    v.At (fun t ↦ k * u t) z := by
  have f : DifferentiableAt ℝ (fun _ : realRadical C P ↦ compactMatrix k) z :=
    differentiableAt_const _
  simp only [FlagVelocity.At,compactMatrix_mul]
  refine ⟨matrixMul_differentiable f h.1,?_⟩
  intro w
  rw [matrixMul_derivative f h.1,h.2]
  simp [matrixMul,mul_assoc]

theorem FlagVelocity.At.continuous (h : v.At u z) : ContinuousAt u z :=
  (compact_embedding C).isInducing.continuousAt_iff.mpr h.1.continuousAt

/-- Translate shrinking neighborhoods by working on the compact quotient. -/
theorem flagOf_local (k l : C.compactGroup) {A : Set (Submodule ℂ V)}
    (ha : A ∈ 𝓝 (flagOf P l)) :
    ∃ B ∈ 𝓝 (flagOf P (k*l)), ∀ t : C.compactGroup, flagOf P (k*t) ∈ B → flagOf P t ∈ A := by
  obtain ⟨O,ho,hopen,hmem⟩ := mem_nhds_iff.mp ha
  have h : IsOpen {g : C.compactGroup | flagOf P (k⁻¹*g) ∈ O} :=
    hopen.preimage ((compact_flag_continuous C P).comp (continuous_const.mul continuous_id))
  obtain ⟨B,hB,hb⟩ := flagOf_open (P := P) h (fun g t e ↦ by
    change flagOf P (k⁻¹*g) ∈ O → flagOf P (k⁻¹*t) ∈ O
    rw [(flagOf_mul_iff k⁻¹ g t).mpr e]; exact id)
  have hiff (t : C.compactGroup) : flagOf P (k*t) ∈ B ↔ flagOf P t ∈ O := by
    rw [hb]
    change flagOf P (k⁻¹*(k*t)) ∈ O ↔ _
    rw [inv_mul_cancel_left]
  exact ⟨B,hB.mem_nhds ((hiff l).mpr hmem),fun t e ↦ ho ((hiff t).mp e)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
