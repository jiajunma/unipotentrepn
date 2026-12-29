import CombUnipotent.Howe.SliceActions

/-!
# The tensor and coinvariant conventions of algebraic Howe duality

The inverse is uniquely determined by pointwise contraction. Source
admissibility supplies a common finite-dimensional image at each
polynomial. No admissibility condition is imposed on the target.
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

open Analysis.SectionTen.HarishChandra

variable (Z : Model s t α β b) (M : HC s X) (hs : ClassicalCover s) (N : HC t Y)

theorem slice_iff (f : Pol ι →ₗ[ℂ] X ⊗[ℂ] Y) :
    Z.PairedLaws M N f ↔ Z.JointLaws (M.restrictedDual hs) N (M.slice.comp f) := by
  constructor
  · intro h
    constructor
    · intro g p l
      simp only [LinearMap.comp_apply,h.source]
      exact M.slice_compact hs g _ _
    · intro A p l
      simp only [LinearMap.comp_apply,h.sourceLie]
      exact M.slice_lie hs A _ _
    · intro k p l
      simp only [LinearMap.comp_apply,h.target,M.slice_left]
    intro B p l
    simp only [LinearMap.comp_apply,h.targetLie,M.slice_left]
  intro h
  constructor
  · intro g p
    apply M.slice_injective hs
    exact LinearMap.ext fun l ↦ (h.source g p l).trans (M.slice_compact hs g _ _).symm
  · intro A p
    apply M.slice_injective hs
    exact LinearMap.ext fun l ↦ (h.sourceLie A p l).trans (M.slice_lie hs A _ _).symm
  · intro k p
    apply M.slice_injective hs
    exact LinearMap.ext fun l ↦ (h.target k p l).trans (M.slice_left _ _ _).symm
  intro B p
  apply M.slice_injective hs
  exact LinearMap.ext fun l ↦ (h.targetLie B p l).trans (M.slice_left _ _ _).symm

def contract_paired :
    Z.AlgebraicPaired M N →ₗ[ℂ] Z.AlgebraicJoint (M.restrictedDual hs) N where
  toFun f := ⟨M.slice.comp f.val,(Z.slice_iff M hs N _).mp f.prop⟩
  map_add' f g := Subtype.ext (LinearMap.ext fun p ↦ map_add M.slice (f.val p) (g.val p))
  map_smul' c f := Subtype.ext (LinearMap.ext fun p ↦ map_smul M.slice c (f.val p))

theorem contract_injective : Function.Injective (Z.contract_paired M hs N) := by
  intro f g e
  apply Subtype.ext
  exact LinearMap.ext fun p ↦ M.slice_injective hs
    (DFunLike.congr_fun (congrArg Subtype.val e) p)

theorem contract_surjective (hm : FiniteTypes M.K) :
    Function.Surjective (Z.contract_paired M hs N) := by
  intro f
  let F := f.val.codRestrict (LinearMap.range M.slice) (Z.joint_in_slice M hs N hm f)
  let e := LinearEquiv.ofInjective _ (M.slice_injective (Y := Y) hs)
  let g := e.symm.toLinearMap.comp F
  have eq : M.slice.comp g = f.val :=
    LinearMap.ext fun p ↦ congrArg Subtype.val (e.apply_symm_apply (F p))
  exact ⟨⟨g,(Z.slice_iff M hs N g).mpr (eq.symm ▸ f.laws)⟩,Subtype.ext eq⟩

def paired_equiv (hm : FiniteTypes M.K) :
    Z.AlgebraicPaired M N ≃ₗ[ℂ] Z.AlgebraicJoint (M.restrictedDual hs) N :=
  LinearEquiv.ofBijective _ ⟨Z.contract_injective M hs N,Z.contract_surjective M hs N hm⟩

theorem paired_equiv_apply (hm : FiniteTypes M.K) (f : Z.AlgebraicPaired M N)
    (p : Pol ι) (l : M.restricted) :
    (Z.paired_equiv M hs N hm f).val p l = M.slice (f.val p) l := rfl

end BMSZ.AC.Model
