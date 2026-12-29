import CombUnipotent.AC.Source

/-! # Lifting an exhausting compact generating space through evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace CompactLift

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

/-- In a spanning set of available lifts one finite subset suffices for
a finite generating space at the specified parameter. -/
theorem finite_lifts (e : Y →ₗ[ℂ] X) (he : Function.Surjective e)
    (Ω : Set Y) (hw : Submodule.span ℂ Ω = ⊤) (U : Submodule ℂ X) [FiniteDimensional ℂ U] :
    ∃ T : Finset Y, (T : Set Y) ⊆ Ω ∧ U ≤ (Submodule.span ℂ (T : Set Y)).map e := by
  obtain ⟨j,hj⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  obtain ⟨B,hB⟩ := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (U.map j)))
  have hb : (B : Set Y) ⊆ Submodule.span ℂ Ω := by
    rw [hw]
    exact fun _ _ ↦ Submodule.mem_top
  obtain ⟨T,hT,ht⟩ := Submodule.subset_span_finite_of_subset_span hb
  have ht' := Submodule.span_le.mpr ht
  rw [hB] at ht'
  refine ⟨T,hT,fun x hx ↦ ⟨j x,ht' ⟨x,hx,rfl⟩,?_⟩⟩
  exact DFunLike.congr_fun hj x

theorem stages_le (M : HC s X) {U P : Submodule ℂ X} (h : U ≤ P)
    (hp : ∀ a x, x ∈ P → M.D a x ∈ P) (n : ℕ) : M.stage U n ≤ P := by
  induction n with
  | zero => rw [HC.stage]; exact bot_le
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ k =>
      rw [HC.stage]
      refine sup_le ih (Submodule.span_le.mpr ?_)
      rintro _ ⟨a,x,hx,rfl⟩
      exact hp a x (ih hx)

theorem range_top (M : HC s X) (U : Submodule ℂ X) (hg : ∀ x, ∃ n, x ∈ M.stage U n)
    (e : Y →ₗ[ℂ] X) (P : Submodule ℂ Y) (hu : U ≤ P.map e)
    (hD : ∀ a y, y ∈ P → ∃ z ∈ P, e z = M.D a (e y)) :
    P.map e = ⊤ := by
  have hp (a : Q.g) (x : X) (hx : x ∈ P.map e) : M.D a x ∈ P.map e := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact hD a y hy
  apply top_unique
  intro x _
  obtain ⟨n,hx⟩ := hg x
  exact stages_le M hu hp n hx

end CompactLift
end BMSZ.Theory.LeviExtension
