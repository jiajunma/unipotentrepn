import CombUnipotent.Symmetric.MarkedSimpleAction

/-! # Stability and finite dimensionality of orbit spans -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory

theorem mem_actionSpan {G : Type} [Group G] (X : Action G) (x : X.V) :
    x ∈ Submodule.span ℂ (Set.range fun g ↦ X.act g x) := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  change X.act 1 x = x
  rw [map_one]
  rfl

theorem actionSpan_stable {G : Type} [Group G] (X : Action G) (x : X.V) (g : G) (v : X.V)
    (hv : v ∈ Submodule.span ℂ (Set.range fun g ↦ X.act g x)) :
    X.act g v ∈ Submodule.span ℂ (Set.range fun g ↦ X.act g x) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨g * h, ?_⟩
    change X.act (g * h) x = X.act g (X.act h x)
    rw [map_mul, Module.End.mul_apply]
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | smul c v hv ihv =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ihv

theorem finite_of_simple_stable {G : Type} [Group G] (X : Action G) (hx : X.Simple)
    (W : Submodule ℂ X.V) [FiniteDimensional ℂ W] (hw : ∀ g v, v ∈ W → X.act g v ∈ W) (x : X.V)
    (hxw : x ∈ W) (hne : x ≠ 0) :
    FiniteDimensional ℂ X.V := by
  rcases hx.2 W W.isClosed_of_finiteDimensional hw with e | e
  · rw [e] at hxw
    exact (hne (by simpa using hxw)).elim
  · refine FiniteDimensional.of_surjective W.subtype ?_
    intro y
    exact ⟨⟨y, by rw [e]; exact Submodule.mem_top⟩, rfl⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
