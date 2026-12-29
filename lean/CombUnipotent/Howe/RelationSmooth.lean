import CombUnipotent.Analysis.NativeCategory
import CombUnipotent.Analysis.StarCompactSubspace

/-!
# The smooth moderate representation on a closed invariant relation

The ambient product has the original topology. On a closed invariant
subspace, extend scalar functionals and dominate each continuous
seminorm by the restriction of a continuous seminorm of the product.
No admissibility or length hypothesis is needed in this construction.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic.RadialGrowth Analysis.StarExact
open scoped NNReal ContDiff

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

omit [IsTopologicalAddGroup E] in
theorem subspace_bound [PolynormableSpace ℂ E] (L : Submodule ℂ E)
    (q : Seminorm ℂ L) (hq : Continuous q) :
    ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ x : L, q x ≤ p x.val := by
  have hu := LinearMap.withSeminorms_induced (PolynormableSpace.withSeminorms ℂ E) L.subtype
  refine hu.induction_add_of_continuous (motive := fun q ↦
    ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ x : L, q x ≤ p x.val) ?_ ?_ ?_ ?_ ?_ hq
  · exact fun i ↦ ⟨i.val, i.prop, fun _ ↦ le_rfl⟩
  · exact ⟨0,continuous_const,fun _ ↦ le_rfl⟩
  · rintro q r ⟨p,hp,hq⟩ ⟨s,hs,hr⟩
    exact ⟨p+s,hp.add hs,fun x ↦ add_le_add (hq x) (hr x)⟩
  · rintro q r h ⟨p,hp,hr⟩
    exact ⟨p,hp,fun x ↦ (h x).trans (hr x)⟩
  rintro q c ⟨p,hp,he⟩
  exact ⟨c • p, continuous_const.mul hp, fun x ↦ mul_le_mul_of_nonneg_left (he x) c.val_nonneg⟩

variable {A : ClassicalGroup} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}

def paired (π : A.G →* (E →L[ℂ] E)) (σ : A.G →* (F →L[ℂ] F)) :
    A.G →* (E × F →L[ℂ] E × F) where
  toFun g := (π g).prodMap (σ g)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change π 1 x.1 = x.1
      rw [map_one, one_apply_eq_self]
    · change σ 1 x.2 = x.2
      rw [map_one, one_apply_eq_self]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change π (g*h) x.1 = π g (π h x.1)
      rw [map_mul, mul_apply_eq_comp]
    · change σ (g*h) x.2 = σ g (σ h x.2)
      rw [map_mul, mul_apply_eq_comp]

theorem paired_smooth (a : SmoothModerate A π) (b : SmoothModerate A σ) :
    SmoothModerate A (paired π σ) := by
  have := a.poly
  have := b.poly
  have := a.separated
  have := b.separated
  have := a.count
  have := b.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := b.complete
  let i := ContinuousLinearMap.inl ℂ E F
  let j := ContinuousLinearMap.inr ℂ E F
  have split (g : A.G) (x : E × F) :
      paired π σ g x = i (π g x.1) + j (σ g x.2) := by
    change (π g x.1, σ g x.2) = (π g x.1, (0:F)) + ((0:E), σ g x.2)
    simp
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  · intro x
    exact (a.strong x.1).prodMk (b.strong x.2)
  · intro γ hγ x L
    simp_rw [split, map_add]
    exact (a.smooth γ hγ x.1 (L.comp i)).add (b.smooth γ hγ x.2 (L.comp j))
  intro p hp
  obtain ⟨k,q,hq,h₁⟩ := a.growth (p.comp i.toLinearMap) (hp.comp i.continuous)
  obtain ⟨l,r,hr,h₂⟩ := b.growth (p.comp j.toLinearMap) (hp.comp j.continuous)
  refine ⟨k+l,q.comp (LinearMap.fst ℂ E F) + r.comp (LinearMap.snd ℂ E F),
    (hq.comp continuous_fst).add (hr.comp continuous_snd),fun g x ↦ ?_⟩
  change p (paired π σ g x) ≤ weight A.native.coord g ^ (k+l) * (q x.1 + r x.2)
  rw [split, mul_add]
  apply (map_add_le_add p _ _).trans
  exact add_le_add ((h₁ g _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (weight_one _ _) (Nat.le_add_right k l)) (apply_nonneg _ _)))
    ((h₂ g _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (weight_one _ _) (Nat.le_add_left l k)) (apply_nonneg _ _)))

theorem restricted_smooth (a : SmoothModerate A π) (L : Submodule ℂ E)
    (hc : IsClosed (L : Set E)) (hs : ∀ g x, x ∈ L → π g x ∈ L) :
    SmoothModerate A (restricted π L hs) := by
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have : IsUniformAddGroup L := .comap L.toAddSubgroup.subtype
  refine ⟨inferInstance, inferInstance,
    TopologicalSpace.firstCountableTopology_induced _ E Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    exact hc.isComplete.completeSpace_coe
  · exact fun x ↦ (a.strong x.val).subtype_mk _
  · intro γ hγ x M
    obtain ⟨f,hf⟩ := StrongDual.exists_extension L M
    simp_rw [← hf]
    exact a.smooth γ hγ x.val f
  intro q hq
  obtain ⟨p,hp,hp'⟩ := subspace_bound L q hq
  obtain ⟨k,r,hr,he⟩ := a.growth p hp
  exact ⟨k,r.comp L.subtype,hr.comp continuous_subtypeVal,
    fun g x ↦ (hp' _).trans (he g x.val)⟩

end BMSZ.Howe.Scale
