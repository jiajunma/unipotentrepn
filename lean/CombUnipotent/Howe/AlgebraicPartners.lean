import CombUnipotent.Howe.PolynomialOccurrence

/-!
# Algebraic pairing is invariant under isomorphism in either argument
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y}
  {R : HC s U} {T : HC t Z'}

theorem Matches.transport (h : Z.Matches M N) (hm : M.Isomorphic R) (hn : N.Isomorphic T) :
    Z.Matches R T := by
  obtain ⟨f,hf⟩ := h
  have he := Z.paired_laws M N f
  obtain ⟨e,h₁⟩ := hm
  obtain ⟨d,h₂⟩ := hn
  let E := TensorProduct.congr e d
  have hr (A : Module.End ℂ X) (B : Module.End ℂ U)
      (h : ∀ x, e (A x) = B (e x)) (v : X ⊗[ℂ] Y) :
      E (A.rTensor Y v) = B.rTensor Z' (E v) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => simp [E,h]
    | add u v hu hv => simp [hu,hv]
  have hl (A : Module.End ℂ Y) (B : Module.End ℂ Z')
      (h : ∀ y, d (A y) = B (d y)) (v : X ⊗[ℂ] Y) :
      E (A.lTensor X v) = B.lTensor U (E v) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => simp [E,h]
    | add u v hu hv => simp [hu,hv]
  have law : Z.PairedLaws R T (E.toLinearMap.comp f.val) := by
    constructor
    · intro g p
      rw [LinearMap.comp_apply,he.source]
      exact hr _ _ (h₁.compact g) _
    · intro A p
      rw [LinearMap.comp_apply,he.sourceLie]
      exact hr _ _ (h₁.lie A) _
    · intro g p
      rw [LinearMap.comp_apply,he.target]
      exact hl _ _ (h₂.compact g) _
    intro A p
    rw [LinearMap.comp_apply,he.targetLie]
    exact hl _ _ (h₂.lie A) _
  refine ⟨⟨_,law⟩,fun k ↦ hf (Subtype.ext (LinearMap.ext fun p ↦ E.injective ?_))⟩
  exact (DFunLike.congr_fun (congrArg Subtype.val k) p).trans (map_zero E).symm

theorem matches_iso (Z : Model s t α β b) (hm : M.Isomorphic R) (hn : N.Isomorphic T) :
    Z.Matches M N ↔ Z.Matches R T :=
  ⟨fun h ↦ h.transport hm hn,fun h ↦ h.transport hm.symm hn.symm⟩

end BMSZ.AC.Model
