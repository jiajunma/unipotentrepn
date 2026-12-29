import CombUnipotent.Howe.FullTensor

/-!
# Identity, composition and linearity on the full smooth lift
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Heisenberg QuotientDual
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
  (f : E →L[ℂ] F) (hf : ∀ g x, f (π g x) = σ g (f x))

theorem fullMap_ext {u v : LiftSpace P.ω π →L[ℂ] LiftSpace P.ω σ}
    (h : ∀ x y, u ((differences P.ω π).mkQ (pureTensor x y)) =
      v ((differences P.ω π).mkQ (pureTensor x y))) : u = v := by
  have : T2Space (LiftSpace P.ω σ) := StarExact.full_t2 (P.diagonalSource σ)
  let N := differences P.ω π
  have e : u.comp N.mkQL = v.comp N.mkQL := CompletedTensor.ext _ _ h
  ext z
  obtain ⟨w,rfl⟩ := N.mkQ_surjective z
  exact DFunLike.congr_fun e w

theorem fullMap_id (π : A.G →* (E →L[ℂ] E)) :
    P.fullMap (π := π) (σ := π) (ContinuousLinearMap.id ℂ E) (fun _ _ ↦ rfl) =
      ContinuousLinearMap.id ℂ _ := by
  apply P.fullMap_ext
  intro x y
  erw [fullMap_pure];rfl

theorem fullMap_zero (π : A.G →* (E →L[ℂ] E)) (σ : A.G →* (F →L[ℂ] F)) :
    P.fullMap (π := π) (σ := σ) 0 (fun g _ ↦ (map_zero (σ g)).symm) = 0 := by
  apply P.fullMap_ext
  intro x y
  rw [fullMap_pure]
  change (differences P.ω σ).mkQ (CompletedTensor.pure 0 y) = 0
  rw [map_zero,LinearMap.zero_apply,map_zero]

theorem fullMap_comp {U : Type} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] {τ : A.G →* (U →L[ℂ] U)}
    (g : F →L[ℂ] U) (hg : ∀ k y, g (σ k y) = τ k (g y)) :
    P.fullMap (π := π) (σ := τ) (g.comp f) (fun k x ↦ by
      rw [ContinuousLinearMap.comp_apply,hf,hg];rfl) =
      (P.fullMap g hg).comp (P.fullMap f hf) := by
  apply P.fullMap_ext
  intro x y
  rw [ContinuousLinearMap.comp_apply,fullMap_pure,fullMap_pure,fullMap_pure];rfl

theorem fullMap_add (g : E →L[ℂ] F) (hg : ∀ k x, g (π k x) = σ k (g x)) :
    P.fullMap (π := π) (σ := σ) (f + g) (fun k x ↦ by
      change f (π k x) + g (π k x) = σ k (f x + g x)
      rw [hf,hg,map_add]) =
      P.fullMap f hf + P.fullMap g hg := by
  apply P.fullMap_ext
  intro x y
  change _ = P.fullMap f hf ((differences P.ω π).mkQ (pureTensor x y)) +
    P.fullMap g hg ((differences P.ω π).mkQ (pureTensor x y))
  rw [fullMap_pure,fullMap_pure,fullMap_pure]
  change (differences P.ω σ).mkQ (CompletedTensor.pure (f x + g x) y) = _
  rw [map_add,LinearMap.add_apply,map_add]
  rfl

theorem fullMap_smul [ContinuousConstSMul ℂ F] (c : ℂ) :
    P.fullMap (π := π) (σ := σ) (c • f) (fun k x ↦ by
      change c • f (π k x) = σ k (c • f x)
      rw [hf,map_smul]) =
      c • P.fullMap f hf := by
  apply P.fullMap_ext
  intro x y
  change _ = c • P.fullMap f hf ((differences P.ω π).mkQ (pureTensor x y))
  rw [fullMap_pure,fullMap_pure]
  change (differences P.ω σ).mkQ (CompletedTensor.pure (c • f x) y) = _
  rw [map_smul,LinearMap.smul_apply,map_smul]
  rfl

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
