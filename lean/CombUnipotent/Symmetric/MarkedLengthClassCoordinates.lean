import CombUnipotent.Symmetric.MarkedLengthClassCharacters
import CombUnipotent.Symmetric.MarkedSheetHomeo

/-! # Compact inclusions for the finite-length comparison -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Analysis.SectionTen MeasureTheory TopologicalSpace

variable {H G : Type} [CommGroup H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
  {V I : Type} [AddCommGroup V] [Module ℂ V] [Finite I]

/-- The image of each ray is a one-parameter subgroup for any continuous
homomorphism, with no injectivity or generation hypothesis. -/
theorem alongRays_post {J E : Type} [Group J] [TopologicalSpace J]
    [AddCommGroup E] [Module ℝ E] (e : J →* G) (he : Continuous e) (r : E → J)
    (v : I → E) (c : Moment.Coordinate V → I → ℂ)
    (hr : OneParameterPaths (alongRays r v c)) :
    OneParameterPaths (alongRays (fun y ↦ e (r y)) v c) := by
  intro j
  obtain ⟨hc, h₀, ha⟩ := hr j
  refine ⟨he.comp hc, (congrArg e h₀).trans (map_one e), fun s t ↦ ?_⟩
  exact (congrArg e (ha s t)).trans (map_mul e _ _)

theorem length_of_coordinates (e : H ≃* G) (hf : Continuous e) (hi : Continuous e.symm)
    (L : Subgroup H) (hm : IsGreatest {U : Subgroup H | IsCompact (U : Set H)} L)
    (P : Moment.Paths V G I) (hp : OneParameterPaths P) :
    LengthComparison (e.toMonoidHom.comp L.subtype) P := by
  obtain ⟨hcomm, htop, _, hL, _⟩ := compact_inclusion e hf hi L hm
  obtain ⟨hK, hT, hS, hG⟩ := compact_source L hm.1
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  obtain ⟨dk, hd, ho, hr⟩ := compact_haar L
  exact lengthComparison _ P dk hL hp

variable {n : ℕ} {x : Marked n} {u : Bool}

theorem ordinary_length_classes (e : x.torus u ≃* G)
    (hf : Continuous e) (hi : Continuous e.symm)
    (v : I → x.motions u) (c : Moment.Coordinate V → I → ℂ) :
    LengthComparison (e.toMonoidHom.comp (x.circleGroup u).subtype)
      (alongRays (fun y : x.motions u ↦ e (ray y)) v c) := by
  letI : SecondCountableTopology (x.torus u) := countable_torus x u
  exact length_of_coordinates e hf hi _ (x.maximal_compact u) _
    (ordinary_chart_paths e hf v c)

theorem lifted_length_classes (e : x.detCover ≃* G)
    (hf : Continuous e) (hi : Continuous e.symm)
    (v : I → x.motions true) (c : Moment.Coordinate V → I → ℂ) :
    LengthComparison (e.toMonoidHom.comp x.circleCover.subtype)
      (alongRays (fun y : x.motions true ↦ e (Det.up y)) v c) := by
  letI : SecondCountableTopology x.detCover := countable_cover x
  have h₀ : OneParameterPaths (alongRays Det.up v c) :=
    alongRays_paths Det.up Det.up_zero Det.up_add Cartan.up_path v c
  exact length_of_coordinates e hf hi _ (x.maximal_compact_cover) _
    (alongRays_post e.toMonoidHom hf Det.up v c h₀)

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
