import CombUnipotent.Analysis.StarCompactInvariant
import CombUnipotent.Analysis.StarClosureAction

/-! # Equivariant descent from an invariant tensor map -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.StarExact Analysis.StarExact.IntegralTests
open MeasureTheory QuotientDual CompletedTensor
open scoped Classical
attribute [local instance] StarExact.full_smul

variable {G D E T Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]

variable (π : G → E →L[ℂ] E) (a : G → T →L[ℂ] T) (p : CompletedTensor E T →L[ℂ] Y)
  (v : D → T →L[ℂ] T) (hv : ∀ k g z, v k (a g z) = a g (v k z))
  (χ : D → ℂ) (t : D → Y →L[ℂ] Y)

theorem descend
    (h : ∀ g x z, p (pureTensor (π g x) (a g z)) = p (pureTensor x z))
    (ht : ∀ k x z, χ k • p (pureTensor x (v k z)) = t k (p (pureTensor x z))) :
    ∃ L : Full (StarExact.diagonal π a) →L[ℂ] Y,
      (∀ z, L (StarExact.proj (StarExact.diagonal π a) z) = p z) ∧
      ∀ k w, L (χ k • second π a (v k) (hv k) w) = t k (L w) := by
  let r := StarExact.diagonal π a
  have hi (g : G) : p.comp (r g) = p := by
    apply CompletedTensor.ext
    intro x z
    rw [ContinuousLinearMap.comp_apply]
    exact (congrArg p (map_pure _ _ _ _)).trans (h g x z)
  have hk := relations_le_ker r p.toLinearMap p.isClosed_ker
    (fun g z ↦ DFunLike.congr_fun (hi g) z)
  let L := (relations r).liftQL p hk
  have he (z) : L (StarExact.proj r z) = p z := rfl
  refine ⟨L,he,fun k w ↦ ?_⟩
  have ha : L.comp (χ k • second π a (v k) (hv k)) = (t k).comp L := by
    apply full_ext
    intro x z
    change L (χ k • second π a (v k) (hv k)
      (StarExact.proj (StarExact.diagonal π a) (pureTensor x z))) = _
    rw [second_pure,map_smul]
    exact ht k x z
  exact DFunLike.congr_fun ha w

end BMSZ.Theory.GoodIntegral.FullBound
