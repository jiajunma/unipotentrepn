import CombUnipotent.Howe.AlgebraicArrows
import CombUnipotent.AC.ExactProjection
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The full polynomial lift preserves surjections

The tensor map carries the whole source relation space onto the
next relation space. The induced projection is determined on pure
classes independently of the choices realizing the two target actions.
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
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]

variable (Z : Model s t α β b) {M : HC s X} {N : HC s Y} (f : HC.Projection M N)
  {T : HC t (Z.Full M)} {R : HC t (Z.Full N)}

theorem projection_relations :
    (Z.relations M).map (f.p.lTensor (Pol ι)) = Z.relations N := by
  rw [relations,relations,Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext z
  constructor
  · rintro ⟨_,⟨A,p,x,rfl⟩|⟨g,p,x,rfl⟩,rfl⟩
    · exact .inl ⟨A,p,f.p x,by simp only [map_add,LinearMap.lTensor_tmul,f.respects.lie]⟩
    exact .inr ⟨g,p,f.p x,by simp only [map_sub,LinearMap.lTensor_tmul,f.respects.compact]⟩
  rintro (⟨A,p,y,rfl⟩|⟨g,p,y,rfl⟩)
  · obtain ⟨x,rfl⟩ := f.onto y
    exact ⟨_,.inl ⟨A,p,x,rfl⟩,by simp only [map_add,LinearMap.lTensor_tmul,f.respects.lie]⟩
  obtain ⟨x,rfl⟩ := f.onto y
  exact ⟨_,.inr ⟨g,p,x,rfl⟩,by simp only [map_sub,LinearMap.lTensor_tmul,f.respects.compact]⟩

def polynomialMap : Z.Full M →ₗ[ℂ] Z.Full N :=
  (Z.relations M).mapQ (Z.relations N) (f.p.lTensor (Pol ι))
    (Submodule.map_le_iff_le_comap.mp (Z.projection_relations f).le)

theorem polynomialMap_apply (p : Pol ι) (x : X) :
    Z.polynomialMap f (Z.q M p x) = Z.q N p (f.p x) :=
  rfl

theorem polynomialMap_onto : Function.Surjective (Z.polynomialMap f) := by
  intro y
  obtain ⟨w,rfl⟩ := (Z.relations N).mkQ_surjective y
  obtain ⟨z,rfl⟩ := LinearMap.lTensor_surjective (Pol ι) f.onto w
  exact ⟨(Z.relations M).mkQ z,rfl⟩

theorem polynomialMap_respects (hm : Z.Realizes M T) (hn : Z.Realizes N R) :
    T.Respects R (Z.polynomialMap f) := by
  constructor
  · intro k
    have e : (Z.polynomialMap f).comp (T.K k) = (R.K k).comp (Z.polynomialMap f) := by
      apply Z.on_classes M
      intro p x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← Z.q_target M hm,
        polynomialMap_apply,polynomialMap_apply,Z.q_target N hn]
    exact DFunLike.congr_fun e
  intro A
  have e : (Z.polynomialMap f).comp (T.D A) = (R.D A).comp (Z.polynomialMap f) := by
    apply Z.on_classes M
    intro p x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← Z.q_targetLie M hm,
      polynomialMap_apply,polynomialMap_apply,Z.q_targetLie N hn]
  exact DFunLike.congr_fun e

def polynomialProjection (hm : Z.Realizes M T) (hn : Z.Realizes N R) : HC.Projection T R :=
  ⟨Z.polynomialMap f,Z.polynomialMap_respects f hm hn,Z.polynomialMap_onto f⟩

theorem full_projection (hm : Z.Realizes M T) (hn : Z.Realizes N R) :
    ∃! g : HC.Projection T R, ∀ p x, g.p (Z.q M p x) = Z.q N p (f.p x) := by
  refine ⟨Z.polynomialProjection f hm hn,Z.polynomialMap_apply f,?_⟩
  rintro ⟨g,hg,ho⟩ h
  have e : g = Z.polynomialMap f := Z.on_classes M fun p x ↦
    (h p x).trans (Z.polynomialMap_apply f p x).symm
  subst g
  rfl

end BMSZ.AC.Model
