import CombUnipotent.Annihilator.HighestWeight
import CombUnipotent.Annihilator.CoverSeries
import CombUnipotent.Annihilator.CoverQuotient
import CombUnipotent.Annihilator.TestLength

/-! # Labelled series from a finite test space and simple subquotients
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {I : Type}

theorem factor_equivalent {M N L : Fibre R} {U T : Submodule ℂ M.V}
    (f : Factor M N U T) (h : Equivalent N L) : Nonempty (Factor M L U T) := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨f.stable, e.toLinearMap.comp f.q, e.surjective.comp f.surj, ?_, ?_⟩⟩
  · intro v
    exact (map_eq_zero_iff e e.injective).trans (f.kernel v)
  · intro a v
    exact (congrArg e (f.action a v)).trans (he a (f.q v))

/-- A separate criterion for each actual simple layer, without a
choice of compatible maps between different layers. -/
theorem series_of_test (M : Fibre R) (Y : I → Fibre R)
    (W : Submodule ℂ M.V) (hf : FiniteDimensional ℂ W)
    (hd : ∀ U T : Submodule ℂ M.V, U < T →
      (∀ a, ∀ x ∈ U, M.d a x ∈ U) → (∀ a, ∀ x ∈ T, M.d a x ∈ T) →
      ∃ x : M.V, x ∈ W ∧ x ∈ T ∧ x ∉ U)
    (hl : ∀ (N : Fibre R) {U T : Submodule ℂ M.V}, N.Simple →
      Factor M N U T → ∃ i, Equivalent N (Y i)) :
    ∃ l, Series M Y ⊤ l := by
  let _ : Module R M.V := Module.compHom M.V M.d.toRingHom
  let _ : IsScalarTower ℂ R M.V := IsScalarTower.of_algebraMap_smul fun c v ↦ by
    change M.d (algebraMap ℂ R c) v = c • v
    rw [M.d.commutes]
    rfl
  have h : IsFiniteLength R M.V := of_test_space W hf fun U T ht ↦
    hd (U.restrictScalars ℂ) (T.restrictScalars ℂ)
      (lt_of_le_not_ge (fun _ hx ↦ ht.le hx) fun he ↦ ht.not_ge (fun _ hx ↦ he hx))
      (fun a _ hx ↦ U.smul_mem a hx) (fun a _ hx ↦ T.smul_mem a hx)
  apply series_of_covers Y h
  intro U T hu
  obtain ⟨N, hn, ⟨f⟩⟩ := cover_factor hu
  obtain ⟨i, he⟩ := hl N hn f
  exact ⟨i, factor_equivalent f he⟩

end BMSZ.Counting.Continuation.AV.Composition
