import CombUnipotent.Theory.WavefrontKKSDisjoint

/-! # The assembled measure on an arbitrary injective parametrization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (a : KKSAtlas z)

theorem KKSAtlas.glue {T : Set (Chart V)} (ht : MeasurableSet T) {ν : Measure (Chart V)}
    (hn : ∀ᵐ x ∂ν, x ∈ stratum z)
    (h : ∀ n, (a.patch n).measure.restrict T = ν.restrict (a.patch n).target) :
    a.measure.restrict T = ν := by
  have he (n : ℕ) : ((a.patch n).measure.restrict (a.region n)).restrict T =
      ν.restrict (a.region n) := by
    rw [Measure.restrict_restrict ht,Set.inter_comm,
      ← Measure.restrict_restrict (a.region_measurable n),h n,
      Measure.restrict_restrict (a.region_measurable n),
      Set.inter_eq_self_of_subset_left (a.region_subset n)]
  rw [KKSAtlas.measure,Measure.restrict_sum _ ht,funext he,
    ← Measure.restrict_iUnion a.region_pairwise a.region_measurable]
  exact Measure.restrict_eq_self_of_ae_mem (hn.mono fun _ hx ↦ a.region_cover hx)

theorem KKSAtlas.patch_restrict (p : KKSChart z) :
    a.measure.restrict p.target = p.measure :=
  a.glue p.open_target.measurableSet p.concentrated
    (fun n ↦ (a.patch n).overlap_target p)

theorem KKSAtlas.positive (x : Chart V) (hx : x ∈ stratum z)
    (U : Set (Chart V)) (hu : U ∈ 𝓝 x) : 0 < a.measure U := by
  obtain ⟨p,hp⟩ := kks_atlas z x hx
  have h := p.positive_at hp hx hu
  rw [← a.patch_restrict p] at h
  exact lt_of_lt_of_le h (Measure.restrict_le_self U)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
