import CombUnipotent.Theory.WavefrontPatchExistence

/-! # The open parameter set of an isolated branch -/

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

variable {hp : Isotropic C P} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C zs}
  (W : PatchWindow hp N u v A c)

abbrev PatchWindow.Parameters := BranchDomain C P (ModelSpace W.source.dim)

def PatchWindow.rectangle : Set W.Parameters :=
  Set.univ ×ˢ (W.source.domain ×ˢ W.compact.domain)

def PatchWindow.point : W.Parameters → Chart V :=
  sectionPoint hp W.compact.rep W.source.coord

def PatchWindow.area : Set W.Parameters := W.rectangle ∩ (W.point ⁻¹' W.target)

theorem PatchWindow.point_eq (p : W.Parameters) :
    W.point p = planePoint hp (W.compact.rep p.2.2) (W.source.coord p.2.1) p.1 := rfl

theorem PatchWindow.measurable : Measurable W.point := by
  have hm : Measurable (fun p : W.Parameters ↦ (W.compact.rep p.2.2,W.source.coord p.2.1,p.1)) :=
    (W.compact.measurable.comp (measurable_snd.comp measurable_snd)).prodMk
      ((W.source.measurable.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)
  change Measurable (fun p : W.Parameters ↦ W.point p)
  simpa only [W.point_eq,Function.comp_def] using (planePoint_continuous hp).measurable.comp hm

theorem PatchWindow.open_rectangle : IsOpen W.rectangle :=
  isOpen_univ.prod (W.source.open_domain.prod W.compact.open_domain)

theorem PatchWindow.open_area : IsOpen W.area := by
  rw [isOpen_iff_mem_nhds]
  intro p hp'
  apply inter_mem (W.open_rectangle.mem_nhds hp'.1)
  have h : DifferentiableAt ℝ W.point p :=
    sectionPoint_diff hp (k := W.compact.rep) (n := W.source.coord) (p := p)
      (W.compact.differential p.2.2 hp'.1.2.2) (W.source.density p.2.1 hp'.1.2.1).1
  exact h.continuousAt.preimage_mem_nhds (W.open_target.mem_nhds hp'.2)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
