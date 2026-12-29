import CombUnipotent.Symmetric.MarkedScalarIrrep
import CombUnipotent.Theory.Continuous
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The finite-dimensional comparison with simple Hausdorff actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory

variable {G : Type} [Group G] (X Y : Action G) [FiniteDimensional ℂ X.V] [FiniteDimensional ℂ Y.V]

theorem simple_iff : X.Simple ↔ X.act.IsIrreducible := by
  constructor
  · rintro ⟨hn, hs⟩
    have : Nontrivial (Subrepresentation X.act) := ⟨⟨⊥, ⊤, fun he ↦
      bot_ne_top (α := Submodule ℂ X.V) (congrArg Subrepresentation.toSubmodule he)⟩⟩
    refine ⟨fun W ↦ ?_⟩
    · exact (hs W.toSubmodule W.toSubmodule.isClosed_of_finiteDimensional
        (fun g _ hv ↦ W.apply_mem_toSubmodule g hv)).imp
        (fun he ↦ Subrepresentation.toSubmodule_injective he)
        (fun he ↦ Subrepresentation.toSubmodule_injective he)
  · intro hi
    refine ⟨?_, fun W _ hw ↦ ?_⟩
    · by_contra h
      have := not_nontrivial_iff_subsingleton.mp h
      exact bot_ne_top (α := Subrepresentation X.act)
        (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · let U : Subrepresentation X.act := ⟨W, fun g {_} hv ↦ hw g _ hv⟩
      exact (eq_bot_or_eq_top U).imp (congrArg Subrepresentation.toSubmodule)
        (congrArg Subrepresentation.toSubmodule)

def ofSimple (hx : X.Simple) : FiniteIrrep G where
  V := X.V
  act := X.act
  simple := (simple_iff X).mp hx

theorem ofSimple_eq (hx : X.Simple) (hy : Y.Simple) :
    (ofSimple X hx).classOf = (ofSimple Y hy).classOf ↔
      ∃ f : X.V ≃L[ℂ] Y.V, ∀ g v, f (X.act g v) = Y.act g (f v) := by
  rw [class_eq]
  constructor
  · rintro ⟨e⟩
    let f : X.V ≃ₗ[ℂ] Y.V := e.toLinearEquiv
    exact ⟨f.toContinuousLinearEquiv, fun g v ↦ DFunLike.congr_fun (e.isIntertwining' g) v⟩
  · rintro ⟨f, hf⟩
    exact ⟨Representation.Equiv.mk f.toLinearEquiv (fun g ↦ LinearMap.ext (hf g))⟩

abbrev lineAction (χ : G →* ℂ) : Action G where
  V := ℂ
  act := characterLine χ
  cont g := (characterLine χ g).continuous_of_finiteDimensional

theorem lineAction_simple (χ : G →* ℂ) : (lineAction χ).Simple :=
  (simple_iff (lineAction χ)).mpr (line χ).simple

theorem lineAction_class (χ : G →* ℂ) :
    (ofSimple (lineAction χ) (lineAction_simple χ)).classOf = (line χ).classOf := rfl

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
