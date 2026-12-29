import CombUnipotent.Analysis.ThetaDeck

/-!
# Source maps on the full smooth lift

On the completed tensor product the twisted deck average induces
the identity modulo the closed span of the source differences.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Symplectic Heisenberg QuotientDual CompletedTensor
attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : A.G →* (E →L[ℂ] E)} {ρ : A.G →* (Y →L[ℂ] Y)}

theorem full_map (f : Y →L[ℂ] E) (hf : ∀ g y, f (ρ g y) = π g (f y)) :
    ∃ q : (CompletedTensor Y (Model P.dim) ⧸ differences P.ω ρ) →L[ℂ]
      (CompletedTensor E (Model P.dim) ⧸ differences P.ω π),
      (∀ g v, q (full P.ω ρ g v) = full P.ω π g (q v)) ∧
        ∀ w, q ((differences P.ω ρ).mkQL w) =
          (differences P.ω π).mkQL (map f (ContinuousLinearMap.id ℂ _) w) := by
  let N := differences P.ω ρ
  let R := differences P.ω π
  let T := map f (ContinuousLinearMap.id ℂ (Model P.dim))
  have hm : N ≤ R.comap T.toLinearMap := by
    apply StarExact.map_relations
    intro g w
    have he : T.comp (map (ρ g) (Symplectic.source P.ω g)) = (map (π g) (Symplectic.source P.ω g)).comp T :=
      CompletedTensor.ext _ _ fun y u ↦ by simp [T,hf]
    exact DFunLike.congr_fun he w
  refine ⟨⟨N.mapQ R T.toLinearMap hm, N.isQuotientMap_mkQ.continuous_iff.mpr
    (R.continuous_mkQ.comp T.continuous)⟩, ?_, fun _ ↦ rfl⟩
  intro g v
  obtain ⟨w,rfl⟩ := N.mkQ_surjective v
  let U := Symplectic.target P.ω
  have he : T.comp (U.onTensor Y g) = (U.onTensor E g).comp T :=
    CompletedTensor.ext _ _ fun y u ↦ by
      simp only [T, ContinuousLinearMap.comp_apply, Positive.Target.onTensor_pure,
        CompletedTensor.map_pure, ContinuousLinearMap.id_apply]
  exact congrArg R.mkQ (DFunLike.congr_fun he w)

variable [PolynormableSpace ℂ E] (z : Deck A)

theorem deck_tensor (π : A.G →* (E →L[ℂ] E)) (x : E) (u : Model P.dim) :
    (differences P.ω π).mkQL (pureTensor (P.deckAverage π z x) u) =
      (differences P.ω π).mkQL (pureTensor x u) := by
  let R := differences P.ω π
  have he : R.mkQL (map (π z.k.val) (Symplectic.source P.ω z.k.val) (pureTensor x u)) =
      R.mkQL (pureTensor x u) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z.k.val, pureTensor x u, rfl⟩))
  rw [CompletedTensor.map_pure, show Symplectic.source P.ω z.k.val u = P.sourceCharacter z.k • u from P.deck_action z u] at he
  change R.mkQL (CompletedTensor.pure (π z.k.val x) (P.sourceCharacter z.k • u)) = R.mkQL (CompletedTensor.pure x u) at he
  rw [map_smul] at he
  change R.mkQL (CompletedTensor.pure (P.deckAverage π z x) u) = R.mkQL (CompletedTensor.pure x u)
  rw [deckAverage_apply, map_smul, map_add, map_smul, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_smul, map_add, he, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem full_surjection (f : Y →L[ℂ] E) (hf : ∀ g y, f (ρ g y) = π g (f y))
    (p : E →L[ℂ] Y) (hp : ∀ x, f (p x) = P.deckAverage π z x) :
    ∃ q : (CompletedTensor Y (Model P.dim) ⧸ differences P.ω ρ) →L[ℂ]
      (CompletedTensor E (Model P.dim) ⧸ differences P.ω π),
      Function.Surjective q ∧ ∀ g v, q (full P.ω ρ g v) = full P.ω π g (q v) := by
  obtain ⟨q,hq,hr⟩ := P.full_map f hf
  refine ⟨q, ?_, hq⟩
  let R := differences P.ω π
  let N := differences P.ω ρ
  have : IsClosed (R : Set (CompletedTensor E (Model P.dim))) := StarExact.relations_closed _
  let T := map p (ContinuousLinearMap.id ℂ (Model P.dim))
  have he : q.comp (N.mkQL.comp T) = R.mkQL := by
    apply CompletedTensor.ext
    intro x u
    change q (N.mkQL (map p _ (pureTensor x u))) = _
    rw [hr, CompletedTensor.map_pure, CompletedTensor.map_pure, hp]
    exact P.deck_tensor z π x u
  intro v
  obtain ⟨w,rfl⟩ := R.mkQ_surjective v
  exact ⟨N.mkQL (T w), DFunLike.congr_fun he w⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
