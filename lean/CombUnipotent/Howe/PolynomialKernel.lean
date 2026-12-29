import CombUnipotent.Howe.PolynomialProjection
import CombUnipotent.AC.HCIrreducible

/-!
# Kernel and composition for a full polynomial projection

Tensor exactness and the equality on both sets of relations give a
kernel formula on the actual quotient before taking associated graded.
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

theorem polynomialMap_kernel :
    (Z.polynomialMap f).ker =
      Submodule.span ℂ {z | ∃ p x, f.p x = 0 ∧ Z.q M p x = z} := by
  have he := (lTensor_exact (Pol ι) f.p.exact_subtype_ker_map f.onto).linearMap_ker_eq
  rw [polynomialMap,Submodule.ker_mapQ,← Z.projection_relations f,Submodule.comap_map_eq,
    Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq,he,← LinearMap.range_comp]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul p x => exact Submodule.subset_span ⟨p,x.val,x.prop,rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  rintro _ ⟨p,x,hx,rfl⟩
  exact ⟨p ⊗ₜ[ℂ] (⟨x,hx⟩ : f.p.ker),rfl⟩

theorem polynomialMap_comp {U : Type} [AddCommGroup U] [Module ℂ U]
    {L : HC s U} (g : HC.Projection N L) :
    Z.polynomialMap (M := M) (N := L)
      ⟨g.p.comp f.p,g.respects.comp f.respects,g.onto.comp f.onto⟩ =
      (Z.polynomialMap g).comp (Z.polynomialMap f) := by
  apply Z.on_classes M
  intro p x
  rfl

theorem polynomialMap_id :
    Z.polynomialMap (M := M) (N := M)
      ⟨LinearMap.id,HC.respects_id M,Function.surjective_id⟩ = LinearMap.id :=
  Z.on_classes M fun _ _ ↦ rfl

end BMSZ.AC.Model
