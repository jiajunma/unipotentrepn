import CombUnipotent.Symmetric.MarkedLineDifferential
import CombUnipotent.Analysis.NativeCategory

/-! # Finite length for a finite-dimensional action with weak derivatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis BMSZ.Analysis.StarExact.Decay

variable {G K V I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  (i : K →* G) (π : G →* (E →L[ℂ] E)) [FiniteDimensional ℂ E]

theorem finiteSpace_top : finiteSpace i π = ⊤ := by
  apply top_unique
  intro x _
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k ↦ π (i k) x))
  infer_instance

theorem length_of_finite {P : Moment.Paths V G I} (D : Moment.Differential P π) :
    HarishChandra.FiniteLength (π := π) i D where
  stable := by
    rw [finiteSpace_top]
    exact ⟨(finiteSpace_top i π).ge, fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top⟩
  acc := finite_submodules_acc (HarishChandra.Stable (π := π) i D)
  dcc := finite_submodules_dcc (HarishChandra.Stable (π := π) i D)

variable [TopologicalSpace G] (P : Moment.Paths V G I) (χ : G →* ℂ)
  (hp : OneParameterPaths P) (hc : Continuous χ)

include hp hc in
theorem line_length :
    HarishChandra.FiniteLength (π := operators (lineAction χ)) i (lineDifferential P χ hp hc) :=
  length_of_finite i (operators (lineAction χ)) _

include hp hc in
theorem line_length_unique :
    ∃! D : Moment.Differential P (operators (lineAction χ)),
      HarishChandra.FiniteLength (π := operators (lineAction χ)) i D :=
  ⟨lineDifferential P χ hp hc, line_length i P χ hp hc,
    fun D _ ↦ lineDifferential_unique P χ D _⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
