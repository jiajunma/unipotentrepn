import CombUnipotent.Theory.WavefrontKVelocity
import CombUnipotent.Theory.WavefrontLocalKDomain

/-! # Moving between two representatives of a compact flag -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace CompactDomain
variable (p : CompactDomain C P) (k : C.compactGroup)
  {x y : realRadical C P}

def overlap : Set (realRadical C P) :=
  {x | x ∈ p.domain ∧ flagOf P (k * p.rep x) ∈ p.region}

theorem open_overlap : IsOpen (p.overlap k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h₁ := ((p.differential z hz.1).left k).continuous
  have h₂ : ContinuousAt (fun x ↦ flagOf P (k * p.rep x)) z :=
    (compact_flag_continuous C P).continuousAt.comp h₁
  exact inter_mem (p.open_domain.mem_nhds hz.1) (h₂ (p.open_region.mem_nhds hz.2))

def move (x : realRadical C P) : realRadical C P :=
  if h : x ∈ p.overlap k then (p.cover _ h.2).choose else 0

theorem move_mem (hx : x ∈ p.overlap k) :
    p.move k x ∈ p.domain ∧ flagOf P (p.rep (p.move k x)) = flagOf P (k * p.rep x) := by
  rw [move,dite_eq_left hx]
  exact (p.cover _ hx.2).choose_spec

theorem move_back (hx : x ∈ p.overlap k) :
    flagOf P (k⁻¹ * p.rep (p.move k x)) = flagOf P (p.rep x) := by
  rw [flagOf_mul,(p.move_mem k hx).2,← flagOf_mul,inv_mul_cancel_left]

theorem move_image (hx : x ∈ p.overlap k) : p.move k x ∈ p.overlap k⁻¹ :=
  ⟨(p.move_mem k hx).1,by rw [p.move_back k hx]; exact p.flag x hx.1⟩

theorem move_inv (hx : x ∈ p.overlap k) : p.move k⁻¹ (p.move k x) = x := by
  have h := p.move_mem k⁻¹ (p.move_image k hx)
  exact p.injective h.1 hx.1 (h.2.trans (p.move_back k hx))

theorem move_bij : Set.BijOn (p.move k) (p.overlap k) (p.overlap k⁻¹) := by
  refine ⟨fun _ hx ↦ p.move_image k hx,?_,?_⟩
  · intro x hx y hy e
    rw [← p.move_inv k hx,← p.move_inv k hy,e]
  intro y hy
  refine ⟨p.move k⁻¹ y,?_,?_⟩
  · simpa only [inv_inv] using p.move_image k⁻¹ hy
  simpa only [inv_inv] using p.move_inv k⁻¹ hy

theorem move_diff (hx : x ∈ p.overlap k) : DifferentiableAt ℝ (p.move k) x := by
  obtain ⟨read,hr,he⟩ := p.transition _ hx.2
  have hd := (p.differential x hx.1).left k
  refine (hr.comp x hd.1).congr_of_eventuallyEq ?_
  filter_upwards [(p.open_overlap k).mem_nhds hx,hd.continuous.eventually he] with t ht e
  have d := p.move_mem k ht
  exact p.injective d.1 e.1 (d.2.trans e.2.symm)

end CompactDomain
end BMSZ.Theory.WavefrontRow.Incidence.Germs
