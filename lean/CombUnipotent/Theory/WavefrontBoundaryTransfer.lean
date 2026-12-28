import CombUnipotent.Theory.WavefrontBoundaryComparison

/-! # A chartwise Jacobian estimate controls every Borel image -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z) {U B : Set (Chart V)}
    {f : Chart V → Chart V} {c : ℝ≥0∞}

theorem kirillov_transfer (z : RealClasses C zs) (hu : IsOpen U) (hi : Set.InjOn f U)
    (ho : ∀ x ∈ U, f x ∈ stratum z ↔ x ∈ stratum z)
    (hj : ∀ p : KKSChart z, p.JacobianBound f U c) (hb : MeasurableSet B) (hbu : B ⊆ U) :
    kirillovMeasure z (f '' B) ≤ c * kirillovMeasure z B := by
  let a := kksAtlas z
  let D (n : ℕ) := B ∩ a.region n
  have hd (n : ℕ) : MeasurableSet (D n) := hb.inter (a.region_measurable n)
  have hp : Pairwise (Function.onFun Disjoint D) :=
    fun _ _ h ↦ (a.region_pairwise h).mono Set.inter_subset_right Set.inter_subset_right
  have hs : ⋃ n, D n ⊆ B := Set.iUnion_subset fun _ ↦ Set.inter_subset_left
  have hm : kirillovMeasure z (f '' B) ≤
      kirillovMeasure z (⋃ n, f '' (D n ∩ stratum z)) := by
    apply measure_mono_ae
    filter_upwards [kirillov_concentrated z] with y hy
    rintro ⟨x,hx,rfl⟩
    have h := (ho _ (hbu hx)).mp hy
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (a.region_cover h)
    exact Set.mem_iUnion.mpr ⟨n,x,⟨⟨hx,hn⟩,h⟩,rfl⟩
  refine le_trans (hm.trans (measure_iUnion_le _)) (le_trans ?_
    (mul_le_mul_right (measure_mono hs) c))
  rw [measure_iUnion hp hd,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n ↦ (a.patch n).transfer hu hi (fun x hx ↦ (ho x hx).mpr)
    (hj _) (hd n) (fun _ hx ↦ hbu hx.1) (fun _ hx ↦ a.region_subset n hx.2)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
