import CombUnipotent.Howe.AlgebraicSlices

/-!
# Algebraic paired maps for the real classical dual pairs

All four equivariance equations refer to the actual polynomial
oscillator and the two given Harish-Chandra modules. The target is
their algebraic tensor product, with the source written first.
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

structure PairedLaws (f : Pol ι →ₗ[ℂ] X ⊗[ℂ] Y) : Prop where
  source : ∀ g p, f (a g p) = (M.K g).rTensor Y (f p)
  sourceLie : ∀ A p, f (Z.omega A p) = (M.D A).rTensor Y (f p)
  target : ∀ h p, f (b.move h p) = (N.K h).lTensor X (f p)
  targetLie : ∀ B p, f (Z.omegaLeft B p) = (N.D B).lTensor X (f p)

def AlgebraicPaired : Submodule ℂ (Pol ι →ₗ[ℂ] X ⊗[ℂ] Y) where
  carrier := {f | Z.PairedLaws M N f}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    change Z.PairedLaws M N f at hf
    change Z.PairedLaws M N g at hg
    constructor <;> intros <;>
      simp only [LinearMap.add_apply,hf.source,hg.source,hf.sourceLie,hg.sourceLie,
        hf.target,hg.target,hf.targetLie,hg.targetLie,map_add]
  smul_mem' := by
    intro c f hf
    change Z.PairedLaws M N f at hf
    constructor <;> intros <;>
      simp only [LinearMap.smul_apply,hf.source,hf.sourceLie,hf.target,hf.targetLie,map_smul]

theorem paired_laws (f : Z.AlgebraicPaired M N) : Z.PairedLaws M N f.val := f.prop

end BMSZ.AC.Model
