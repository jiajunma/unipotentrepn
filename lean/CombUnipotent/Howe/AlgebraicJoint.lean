import CombUnipotent.AC.Full
import CombUnipotent.Howe.AlgebraicRelation

/-!
# The algebraic joint space of the normalized polynomial oscillator

The source variable is the tensor input in the coinvariant convention.
A compact action on the polynomial argument moves to the inverse on
the tensor input. The infinitesimal version has a minus sign.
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

variable (Z : Model s t α β b) (M : HC s X) (N : HC t Y)

structure JointLaws (f : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) : Prop where
  source : ∀ g p x, f (a g p) x = f p (M.K g⁻¹ x)
  sourceLie : ∀ A p x, f (Z.omega A p) x = -f p (M.D A x)
  target : ∀ h p x, f (b.move h p) x = N.K h (f p x)
  targetLie : ∀ B p x, f (Z.omegaLeft B p) x = N.D B (f p x)

def jointSpace : Submodule ℂ (Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) where
  carrier := {f | Z.JointLaws M N f}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro k p x
      simp only [LinearMap.add_apply,hf.source,hg.source]
    · intro A p x
      simp only [LinearMap.add_apply,hf.sourceLie,hg.sourceLie,neg_add]
    · intro h p x
      simp only [LinearMap.add_apply,hf.target,hg.target,map_add]
    intro B p x
    simp only [LinearMap.add_apply,hf.targetLie,hg.targetLie,map_add]
  smul_mem' := by
    intro c f hf
    constructor
    · intro k p x
      simp only [LinearMap.smul_apply,hf.source]
    · intro A p x
      simp only [LinearMap.smul_apply,hf.sourceLie,smul_neg]
    · intro h p x
      simp only [LinearMap.smul_apply,hf.target,map_smul]
    intro B p x
    simp only [LinearMap.smul_apply,hf.targetLie,map_smul]

abbrev AlgebraicJoint : Type := ↥(Z.jointSpace M N)

namespace AlgebraicJoint

variable {Z M N} (f : Z.AlgebraicJoint M N)

theorem laws : Z.JointLaws M N f.val := f.prop

theorem nonzero_iff : f ≠ 0 ↔ ∃ p x, f.val p x ≠ 0 := by
  constructor
  · intro h
    by_contra! e
    exact h (Subtype.ext (LinearMap.ext fun p ↦ LinearMap.ext (e p)))
  rintro ⟨p,x,h⟩ rfl
  exact h rfl

theorem separates (hm : M.Irreducible) (hf : f ≠ 0) {x : X}
    (hx : ∀ p, f.val p x = 0) : x = 0 := by
  let L := f.val.flip.ker
  have hi : M.Invariant L := by
    constructor
    · intro g u hu
      have h : ∀ p, f.val p u = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hu)
      apply LinearMap.ext
      intro p
      change f.val p (M.K g u) = 0
      simpa only [f.laws.source,inv_inv] using h (a g⁻¹ p)
    intro A u hu
    have h : ∀ p, f.val p u = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hu)
    apply LinearMap.ext
    intro p
    change f.val p (M.D A u) = 0
    simpa only [f.laws.sourceLie,neg_eq_zero] using h (Z.omega A p)
  have he : L = ⊥ := by
    apply (hm.2 _ hi).resolve_right
    intro e
    obtain ⟨p,u,hu⟩ := f.nonzero_iff.mp hf
    have hm : u ∈ L := e.symm ▸ Submodule.mem_top
    exact hu (DFunLike.congr_fun (LinearMap.mem_ker.mp hm) p)
  have h : x ∈ L := LinearMap.ext hx
  rwa [he,Submodule.mem_bot] at h

theorem spans (hn : N.Irreducible) (hf : f ≠ 0) :
    Submodule.span ℂ {y | ∃ p x, f.val p x = y} = ⊤ := by
  let L : Submodule ℂ Y := Submodule.span ℂ {y | ∃ p x, f.val p x = y}
  have hi : N.Invariant L := by
    constructor
    · intro k
      change L ≤ L.comap (N.K k)
      apply Submodule.span_le.mpr
      rintro _ ⟨p,x,rfl⟩
      exact Submodule.subset_span ⟨_,_,f.laws.target k p x⟩
    intro A
    change L ≤ L.comap (N.D A)
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    exact Submodule.subset_span ⟨_,_,f.laws.targetLie A p x⟩
  refine (hn.2 L hi).resolve_left ?_
  obtain ⟨p,u,hu⟩ := f.nonzero_iff.mp hf
  have h : f.val p u ∈ L := Submodule.subset_span ⟨p,u,rfl⟩
  intro e
  rw [e] at h
  exact hu h

end AlgebraicJoint
end BMSZ.AC.Model
