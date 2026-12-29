import CombUnipotent.Analysis.NativeStarAction

/-! # Comparing the quotient actions after changing the ambient model -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual.PairedEquiv
open MeasureTheory Symplectic StarExact StarExact.IntegralTests CompletedTensor

variable {G H R : Type*} [Group G] [Group H] [Group R] [MeasurableSpace G]
  {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  {α : R →* (U →L[ℂ] U)} {β : R →* (V →L[ℂ] V)} {B : Pairing U V}
  {ρ : R →* (W →L[ℂ] W)} {σ : R →* (Z →L[ℂ] Z)} {C : Pairing W Z}
  {E F X : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {dg : Measure G} {A : G → Pairing E F} {M : G → Pairing U V}
  {P : Seminorm ℂ (CompletedTensor E U)} {Q : Seminorm ℂ (CompletedTensor F V)} {c : ℝ}
  {P' : Seminorm ℂ (CompletedTensor E W)} {Q' : Seminorm ℂ (CompletedTensor F Z)} {c' : ℝ}

/-- The map is determined on representatives, even if the first integral
quotient is already presented on another topological vector space. -/
theorem star_iso (e : PairedEquiv α β B ρ σ C) (b : Paired ρ σ C)
    (j : G →* R) (ι : H →* R) (hc : ∀ g k, Commute (j g) (ι k))
    (I : MatrixIntegral dg A M P Q c)
    (hM : ∀ g u v, M g u v = B (α (j g) u) v)
    (L : MatrixIntegral dg A (fun g ↦ coefficients ρ C (j g)) P' Q' c')
    (t : H →* (X →L[ℂ] X)) (φ : X ≃L[ℂ] (CompletedTensor E U ⧸ I.form.ker))
    (hφ : ∀ k z, φ (t k (φ.symm (I.form.ker.mkQ z))) =
      I.form.ker.mkQ (map (ContinuousLinearMap.id ℂ E) (α (ι k)) z)) :
    ∃ ψ : X ≃L[ℂ] (CompletedTensor E W ⧸ L.form.ker),
      (∀ z, ψ (φ.symm (I.form.ker.mkQ z)) =
        L.form.ker.mkQ (map (ContinuousLinearMap.id ℂ E) e.left.toContinuousLinearMap z)) ∧
      ∀ k x, ψ (t k x) = (b.starTarget j ι hc).onQuotient L k (ψ x) := by
  let T := b.starTarget j ι hc
  let i := (matrix I (B := B) (a := fun g ↦ α (j g)) hM).transport φ.symm
  let l := matrix L (B := C) (a := fun g ↦ ρ (j g)) (fun _ _ _ ↦ rfl)
  have hi : Tracks (φ.symm.toContinuousLinearMap.comp I.form.ker.mkQL)
      (fun k ↦ α (ι k)) t := by
    intro k z
    apply φ.injective
    exact (φ.apply_symm_apply _).trans (hφ k z).symm
  have hl : Tracks L.form.ker.mkQL (fun k ↦ ρ (ι k)) (T.onQuotient L) :=
    fun _ _ ↦ rfl
  exact i.iso l e.left e.exhausts (fun g ↦ e.act (j g)) hi hl (fun k ↦ e.act (ι k))

/-- Transport the formula for a specified family of representatives.
For (7.7) the parameter space is the completed triple tensor. -/
theorem star_iso_on (e : PairedEquiv α β B ρ σ C) (b : Paired ρ σ C)
    (j : G →* R) (ι : H →* R) (hc : ∀ g k, Commute (j g) (ι k))
    (I : MatrixIntegral dg A M P Q c)
    (hM : ∀ g u v, M g u v = B (α (j g) u) v)
    (L : MatrixIntegral dg A (fun g ↦ coefficients ρ C (j g)) P' Q' c')
    (t : H →* (X →L[ℂ] X)) (φ : X ≃L[ℂ] (CompletedTensor E U ⧸ I.form.ker))
    {Y : Type*} (m : Y → X) (n : Y → CompletedTensor E U)
    (hz : ∀ y, φ (m y) = I.form.ker.mkQ (n y))
    (hφ : ∀ k z, φ (t k (φ.symm (I.form.ker.mkQ z))) =
      I.form.ker.mkQ (map (ContinuousLinearMap.id ℂ E) (α (ι k)) z)) :
    ∃ ψ : X ≃L[ℂ] (CompletedTensor E W ⧸ L.form.ker),
      (∀ z, ψ (m z) =
        L.form.ker.mkQ (map (ContinuousLinearMap.id ℂ E) e.left.toContinuousLinearMap (n z))) ∧
      ∀ k x, ψ (t k x) = (b.starTarget j ι hc).onQuotient L k (ψ x) := by
  obtain ⟨ψ,hψ,ht⟩ := e.star_iso b j ι hc I hM L t φ hφ
  refine ⟨ψ,?_,ht⟩
  intro z
  have eq := (congrArg φ.symm (hz z).symm).trans (φ.symm_apply_apply _)
  exact (congrArg ψ eq.symm).trans (hψ (n z))

end BMSZ.Analysis.QuotientDual.PairedEquiv
