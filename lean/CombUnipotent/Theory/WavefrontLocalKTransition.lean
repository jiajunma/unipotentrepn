import CombUnipotent.Theory.WavefrontLocalKInverse

/-! # An ambient differentiable inverse at every compact representative -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {k : realRadical C P → C.compactGroup}
  (r : FlagReading hp k)

omit [FiniteDimensional ℂ V] in
theorem flag_right_cancel {a : C.compactGroup} (ha : flagOf P a = P) (g : C.compactGroup) :
    flagOf P (g*a) = flagOf P g := by
  symm
  rw [← flag_equality,inv_mul_cancel_left]
  exact ha

theorem FlagReading.transition (g : C.compactGroup)
    {z : realRadical C P} (hz : z ∈ r.domain) (he : flagOf P (k z) = flagOf P g) :
    ∃ read : Chart V → realRadical C P, DifferentiableAt ℝ read (compactMatrix g) ∧
      ∀ᶠ h in 𝓝 g, read (compactMatrix h) ∈ r.domain ∧
        flagOf P (k (read (compactMatrix h))) = flagOf P h := by
  let a := g⁻¹*k z
  have h : g*a = k z := mul_inv_cancel_left _ _
  have ha : flagOf P a = P := (flag_equality _ _ _).mpr he.symm
  let L := matrixBilinear.flip (compactMatrix a)
  have hl (t : C.compactGroup) : L (compactMatrix t) = compactMatrix (t*a) :=
    (compactMatrix_mul _ _).symm
  refine ⟨r.read ∘ L,?_,?_⟩
  · have hd : DifferentiableAt ℝ r.read (L (compactMatrix g)) := by
      rw [hl,h]
      exact r.smooth z hz
    exact hd.comp _ L.differentiableAt
  have hc : Tendsto (fun t ↦ t*a) (𝓝 g) (𝓝 (k z)) := by
    rw [← h]
    exact (continuous_id.mul continuous_const).tendsto _
  filter_upwards [hc.eventually (r.right z hz)] with t ht
  rw [Function.comp_apply,hl]
  exact ⟨ht.1,ht.2.trans (flag_right_cancel ha t)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
