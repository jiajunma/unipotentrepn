import CombUnipotent.Theory.WavefrontKKSAtlas

/-! # Disjoint restrictions of the weighted chart measures -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (a : KKSAtlas z)

def KKSAtlas.region (n : ℕ) : Set (Chart V) := disjointed (fun i ↦ (a.patch i).target) n

theorem KKSAtlas.region_measurable (n : ℕ) : MeasurableSet (a.region n) :=
  MeasurableSet.disjointed (fun i ↦ (a.patch i).open_target.measurableSet) n

theorem KKSAtlas.region_subset (n : ℕ) : a.region n ⊆ (a.patch n).target :=
  disjointed_subset _ n

theorem KKSAtlas.region_cover : stratum z ⊆ ⋃ n, a.region n := by
  unfold KKSAtlas.region
  rw [iUnion_disjointed]
  exact a.cover

theorem KKSAtlas.region_pairwise : Pairwise (Function.onFun Disjoint a.region) :=
  disjoint_disjointed _

def KKSAtlas.measure : Measure (Chart V) :=
  Measure.sum fun n ↦ (a.patch n).measure.restrict (a.region n)

theorem KKSAtlas.concentrated : ∀ᵐ t ∂a.measure, t ∈ stratum z :=
  Measure.ae_sum_iff.mpr fun n ↦ ae_restrict_of_ae (a.patch n).concentrated

end BMSZ.Theory.WavefrontRow.Incidence.Germs
