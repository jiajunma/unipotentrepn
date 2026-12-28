import CombUnipotent.Theory.WavefrontKKSSupport

/-! # Countably many exponential charts cover a real orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem stratum_inhabited (z : RealClasses C zs) : (stratum z).Nonempty := by
  induction z using Quotient.inductionOn with
  | _ t => exact ⟨_,chart_mem t.prop.1 t.prop.2⟩

structure KKSAtlas (z : RealClasses C zs) where
  patch : ℕ → KKSChart z
  cover : stratum z ⊆ ⋃ n, (patch n).target

theorem kks_cover (z : RealClasses C zs) : Nonempty (KKSAtlas z) := by
  let : Nonempty (stratum z) := (stratum_inhabited z).to_subtype
  choose p hp using fun x : stratum z ↦ kks_atlas z x.val x.prop
  have hc : stratum z ⊆ ⋃ x : stratum z, (p x).target :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩
  have hl : IsLindelof (stratum z) := IsLindelof.of_coe
  obtain ⟨f,hf⟩ := hl.indexed_countable_subcover _ (fun x ↦ (p x).open_target) hc
  exact ⟨⟨p ∘ f,hf⟩⟩

def kksAtlas (z : RealClasses C zs) : KKSAtlas z := (kks_cover z).some

end BMSZ.Theory.WavefrontRow.Incidence.Germs
