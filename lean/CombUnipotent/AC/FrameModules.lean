import CombUnipotent.AC.SliceBasis
import CombUnipotent.AC.SliceSupport

/-! # Restricting coefficients and their annihilators to the independent coordinates -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open MvPolynomial
open scoped Classical

variable {V δ : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [Fintype δ]
open scoped TensorProduct
namespace Frame
variable (d : Frame Q δ)

/-- Choose the indicated ambient representatives of the slice variables. -/
def ambient : (MvPolynomial δ ℂ) →ₐ[ℂ] Poly V := aeval fun i ↦ X (d.linear i)

/-- Restrict to the slice and express the result in the chosen variables. -/
def expand : Poly V →ₐ[ℂ] (MvPolynomial δ ℂ) := (basisEquiv d).symm.toAlgHom.comp (restrict Q)

theorem restrict_ambient (p : (MvPolynomial δ ℂ)) : restrict Q (d.ambient p) = basisEquiv d p := by
  have he : (restrict Q).comp d.ambient = (basisEquiv d).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change restrict Q (d.ambient (X i)) = basisEquiv d (X i)
    rw [ambient,aeval_X,basisEquiv_X]
    rfl
  exact AlgHom.congr_fun he p

theorem expand_ambient (p : (MvPolynomial δ ℂ)) : d.expand (d.ambient p) = p := by
  change (basisEquiv d).symm (restrict Q (d.ambient p)) = p
  rw [d.restrict_ambient,AlgEquiv.symm_apply_apply]

theorem expand_eval (p : Poly V) (x : Q.p) :
    evaluate x (basisEquiv d (d.expand p)) = ev x.val p := by
  change evaluate x (basisEquiv d ((basisEquiv d).symm (restrict Q p))) = _
  rw [AlgEquiv.apply_symm_apply,eval_restrict]

/-- The closed point condition, expressed before the ambient presentation
of the action is chosen. -/
def locus (M : Type) [AddCommGroup M] [Module (MvPolynomial δ ℂ) M] : Set (Module.End ℂ V) :=
  {y | ∃ h : y ∈ Q.p, ∀ p ∈ Module.annihilator (MvPolynomial δ ℂ) M,
    evaluate (Q := Q) ⟨y,h⟩ (basisEquiv d p) = 0}

abbrev scalar (M : Type) [AddCommGroup M] [Module (Poly V) M] : Module (MvPolynomial δ ℂ) M :=
  Module.compHom M d.ambient.toRingHom

variable {M N : Type} [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]

omit [Fintype δ] in
theorem scalar_tower [Module ℂ M] [IsScalarTower ℂ (Poly V) M] :
    let := d.scalar M
    IsScalarTower ℂ (MvPolynomial δ ℂ) M := by
  let := d.scalar M
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change d.ambient (algebraMap ℂ (MvPolynomial δ ℂ) c) • x = c • x
  rw [d.ambient.commutes,IsScalarTower.algebraMap_smul]

theorem expand_smul (hs : Mixed.OnSlice Q M) (p : Poly V) (m : M) :
    let := d.scalar M
    d.expand p • m = p • m := by
  have he : d.ambient (d.expand p) - p ∈ Module.annihilator (Poly V) M := by
    apply hs
    intro x hx
    rw [map_sub,← eval_restrict (Q := Q) ⟨x,hx⟩,d.restrict_ambient,d.expand_eval,sub_self]
  change d.ambient (d.expand p) • m = _
  exact sub_eq_zero.mp (by rw [← sub_smul]; exact Module.mem_annihilator.mp he m)

theorem locus_eq (hs : Mixed.OnSlice Q M) :
    let := d.scalar M
    d.locus M = Symbols.support Q M := by
  let := d.scalar M
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun p hp ↦ ?_⟩
    rw [← d.expand_eval p ⟨x,hx⟩]
    apply h
    exact Module.mem_annihilator.mpr fun m ↦
      (d.expand_smul hs p m).trans (Module.mem_annihilator.mp hp m)
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun p hp ↦ ?_⟩
    rw [← d.restrict_ambient,eval_restrict]
    exact h (d.ambient p) hp

def restrictMap (f : M →ₗ[Poly V] N) :
    letI := d.scalar M
    letI := d.scalar N
    M →ₗ[(MvPolynomial δ ℂ)] N :=
  letI := d.scalar M
  letI := d.scalar N
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r m ↦ f.map_smul (d.ambient r) m }

end Frame

end BMSZ.AC.Affine
