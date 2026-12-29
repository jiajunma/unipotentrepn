import CombUnipotent.Analysis.NativeRallisDeckSpace
import CombUnipotent.Analysis.NativeRallisDeckSeparation

/-! # The contragredient pairing on the genuine summands -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] (π : A.G →* (E →L[ℂ] E))
  {H : Type} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℂ H] (σ : A.G →* (H →L[ℂ] H)) (B : Pairing E H)

def pair : Pairing (space π) (space σ) :=
  B.compl₁₂ (space π).subtype (space σ).subtype

variable {π σ B} (b : QuotientDual.Paired π σ B)

include d b

theorem adjoint (x : E) (y : H) : B (projection π x) y = B x (projection σ y) := by
  by_cases e : ∃ z : A.G, Sign z
  · obtain ⟨z,hz⟩ := e
    rw [projection_apply d π hz, projection_apply d σ hz]
    refine negative_adjoint B (π z).toLinearMap (σ z).toLinearMap ?_ x y
    intro a c
    have hi : z⁻¹ = z := inv_eq_of_mul_eq_one_left (square d hz.2.1)
    change B (π z a) c = B a (σ z c)
    rw [b.adjoint,hi]
  rw [projection_trivial π e,projection_trivial σ e,one_apply_eq_self,one_apply_eq_self]

theorem pair_project (x : E) (y : H) :
    pair π σ B (project π x) (project σ y) = B x (projection σ y) :=
  paired_corner B (projection π).toLinearMap (projection σ).toLinearMap (adjoint d b)
    (twice d σ) x y

theorem orthogonal (x : E) (y : space σ) :
    B (x - projection π x) y.val = 0 :=
  paired_kernel B (projection π).toLinearMap (projection σ).toLinearMap (adjoint d b)
    x y.val ((mem d σ).mp y.prop)

theorem paired : QuotientDual.Paired (action d π) (action d σ) (pair π σ B) where
  continuous := b.continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  left x h := Subtype.ext
    (left_separation B (projection π).toLinearMap (projection σ).toLinearMap
      (adjoint d b) b.left x.val ((mem d π).mp x.prop) (fun y ↦ h (project σ y)))
  right y h := Subtype.ext
    (right_separation B (projection π).toLinearMap (projection σ).toLinearMap
      (adjoint d b) b.right y.val ((mem d σ).mp y.prop) (fun x ↦ h (project π x)))
  adjoint g x y := b.adjoint g x.val y.val

omit b in
theorem bounded {μ : ℝ}
    (h : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B) :
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile
      (action d π) (pair π σ B) := by
  obtain ⟨Φ,p,q,hΦ,hb,hp,hq,he⟩ := h
  exact ⟨Φ,p.comp (space π).subtype,q.comp (space σ).subtype,hΦ,hb,
    hp.comp continuous_subtypeVal,hq.comp continuous_subtypeVal,fun g x y ↦ he g x.val y.val⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
