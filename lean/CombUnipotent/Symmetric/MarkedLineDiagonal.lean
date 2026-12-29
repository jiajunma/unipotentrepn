import CombUnipotent.Symmetric.MarkedLineLength
import CombUnipotent.Symmetric.MarkedTorusDifferential

/-! # Evaluating the weak operators on ordinary and lifted exponential paths -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open Cartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G K V I : Type} [Group G] [TopologicalSpace G] [Group K]
  [AddCommGroup V] [Module ℂ V]

theorem alongRays_paths {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : E → G) (h₀ : e 0 = 1) (hm : ∀ v w, e (v + w) = e v * e w)
    (he : ∀ v, Continuous fun t : ℝ ↦ e (t • v)) (v : I → E) (c : Moment.Coordinate V → I → ℂ) :
    OneParameterPaths (alongRays e v c) :=
  fun j ↦ ⟨he (v j), one_parameter_of_additive e h₀ hm (v j)⟩

variable {n : ℕ} {x : Marked n} {u : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (B : Basis (Fin n) ℂ W)

/-- Any choice of directions gives the restrictions of the same functional.
Uniqueness of the functional uses all directions before restriction. -/
theorem diagonal_line (e : x.motions u → G)
    (h₀ : e 0 = 1) (hm : ∀ v w, e (v + w) = e v * e w)
    (he : ∀ v, Continuous fun t : ℝ ↦ e (t • v))
    (i : K →* G) (χ : G →* ℂ) (hc : Continuous χ)
    (v : I → x.motions u) (c : Moment.Coordinate V → I → ℂ) :
    ∃! d : Dual ℂ (diagonalLie B), HasCartanDifferential B e χ d ∧
      ∃ D : Moment.Differential (alongRays e v c) (operators (lineAction χ)),
        HarishChandra.FiniteLength (π := operators (lineAction χ)) i D ∧
        ∀ j z, D.atLine j z = d ((diagonalEquiv B).symm (v j).val) * z := by
  obtain ⟨d, hd, hu⟩ := exists_cartan_differential B e h₀ hm he χ hc
  have hp := alongRays_paths e h₀ hm he v c
  refine ⟨d, ⟨hd, lineDifferential _ χ hp hc, line_length i _ χ hp hc, ?_⟩,
    fun _ h ↦ hu _ h.1⟩
  exact fun j z ↦ derivative_scalar_apply e χ (v j) _ (hd (v j)) z

theorem torus_line (χ : x.torus u →* ℂ) (hc : Continuous χ)
    (v : I → x.motions u) (c : Moment.Coordinate V → I → ℂ) :
    ∃! d : Dual ℂ (diagonalLie B), HasCartanDifferential B ray χ d ∧
      ∃ D : Moment.Differential (alongRays ray v c) (operators (lineAction χ)),
        HarishChandra.FiniteLength (π := operators (lineAction χ)) (x.circleGroup u).subtype D ∧
        ∀ j z, D.atLine j z = d ((diagonalEquiv B).symm (v j).val) * z :=
  diagonal_line B ray ray_zero ray_add ray_path _ χ hc v c

theorem lift_line (χ : x.detCover →* ℂ) (hc : Continuous χ)
    (v : I → x.motions true) (c : Moment.Coordinate V → I → ℂ) :
    ∃! d : Dual ℂ (diagonalLie B), HasCartanDifferential B Det.up χ d ∧
      ∃ D : Moment.Differential (alongRays Det.up v c) (operators (lineAction χ)),
        HarishChandra.FiniteLength (π := operators (lineAction χ)) x.circleCover.subtype D ∧
        ∀ j z, D.atLine j z = d ((diagonalEquiv B).symm (v j).val) * z :=
  diagonal_line B Det.up Det.up_zero Det.up_add up_path _ χ hc v c

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
