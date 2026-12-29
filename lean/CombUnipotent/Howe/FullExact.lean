import CombUnipotent.Howe.FullKernel

/-!
# Right exactness on all real normalized pairs

The image of the preceding lifted map is closed by the smooth
closed image theorem, so taking the closed span at the tensor stage
does not enlarge this image. No splitting in the source category
is required.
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

variable {U : Type} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] {τ : A.G →* (U →L[ℂ] U)}
  (q : F →L[ℂ] U) (hq : ∀ g y, q (σ g y) = τ g (q y))

theorem fullMap_complex (h : ∀ x, q (f x) = 0) :
    (P.fullMap f hf).range ≤ (P.fullMap q hq).ker := by
  have hz : (P.fullMap q hq).comp (P.fullMap f hf) = 0 := by
    apply P.fullMap_ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,fullMap_pure,fullMap_pure,h]
    change (differences P.ω τ).mkQ (CompletedTensor.pure 0 y) = 0
    rw [map_zero,LinearMap.zero_apply,map_zero]
  rintro _ ⟨z,rfl⟩
  exact DFunLike.congr_fun hz z

variable (a : CasselmanWallach P.source π) (b : CasselmanWallach P.source σ)
  (c : CasselmanWallach P.source τ) (hs : Function.Surjective q) (he : q.ker = f.range)
include a b c hs he

theorem fullMap_exact :
    (P.fullMap q hq).ker = (P.fullMap f hf).range := by
  have := b.poly
  have := b.count
  have := c.poly
  refine le_antisymm ?_ (P.fullMap_complex f hf q hq (fun x ↦
    show f x ∈ q.ker by rw [he]; exact ⟨x,rfl⟩))
  apply P.fullMap_ker_le q hq hs (P.source_open q b c hs) _ (P.fullMap_closed f hf a b)
  intro x hx u
  obtain ⟨y,rfl⟩ := show x ∈ f.range by rw [← he]; exact hx
  exact ⟨_,P.fullMap_pure f hf y u⟩

theorem fullMap_right_exact :
    IsClosed (Set.range (P.fullMap f hf)) ∧
    (P.fullMap q hq).ker = (P.fullMap f hf).range ∧
    IsOpenMap (P.fullMap q hq) ∧ Function.Surjective (P.fullMap q hq) :=
  ⟨P.fullMap_closed f hf a b,P.fullMap_exact f hf q hq a b c hs he,
    P.fullMap_surjective q hq b c hs⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
