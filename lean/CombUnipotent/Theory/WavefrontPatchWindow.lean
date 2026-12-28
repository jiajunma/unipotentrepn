import CombUnipotent.Theory.WavefrontPatchFlags

/-! # A target window covered by one compact and one middle parametrization -/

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

variable (hp : Isotropic C P)
    {c : ℝ≥0} {Q : Submodule ℂ V} {A : Set (Submodule ℂ V)}

/-- One local branch, obtained independently of any integral identity. -/
structure PatchWindow (hp : Isotropic C P) (N : Module.End ℂ (middle C P))
    (u : RealClasses hp.adapted.space ys) (v : RealClasses C zs)
    (A : Set (Submodule ℂ V)) (c : ℝ≥0) where
  compact : CompactPatch C P c
  region_le : compact.region ⊆ A
  source : OrbitPatch u
  target : Set (Chart V)
  open_target : IsOpen target
  detected : ∀ x ∈ target, (flags hp N (chart.symm x)).Nonempty → x ∈ stratum v
  unique : ∀ x ∈ target, x ∈ stratum v → ∃! Q, Q ∈ flags hp N (chart.symm x) ∧ Q ∈ A
  captured : ∀ x ∈ target, x ∈ stratum v → ∃ z ∈ compact.domain,
    flagOf P (compact.rep z) ∈ flags hp N (chart.symm x) ∧
      readAt hp (compact.rep z) x ∈ source.coord '' source.domain

variable {hp} {u : RealClasses hp.adapted.space ys} {v : RealClasses C zs}
    (W : PatchWindow hp N u v A c)

theorem PatchWindow.small {x : Chart V} (hx : x ∈ W.target)
    (hf : Q ∈ flags hp N (chart.symm x)) (ha : Q ∈ A) : Q ∈ W.compact.region := by
  have ht := W.detected x hx ⟨Q,hf⟩
  obtain ⟨z,hz,hg,_⟩ := W.captured x hx ht
  have he := W.compact.flag z hz
  rw [(W.unique x hx ht).unique ⟨hf,ha⟩ ⟨hg,W.region_le he⟩]
  exact he

theorem PatchWindow.recovered {x : Chart V} (hx : x ∈ W.target)
    {z : realRadical C P} (hz : z ∈ W.compact.domain)
    (hf : flagOf P (W.compact.rep z) ∈ flags hp N (chart.symm x)) :
    readAt hp (W.compact.rep z) x ∈ W.source.coord '' W.source.domain := by
  have ht := W.detected x hx ⟨_,hf⟩
  obtain ⟨w,hw,hg,h⟩ := W.captured x hx ht
  have he := (W.unique x hx ht).unique ⟨hf,W.region_le (W.compact.flag z hz)⟩
    ⟨hg,W.region_le (W.compact.flag w hw)⟩
  rw [W.compact.injective hz hw he]
  exact h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
