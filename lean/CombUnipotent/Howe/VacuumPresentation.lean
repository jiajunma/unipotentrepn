import CombUnipotent.Howe.VacuumReal
import CombUnipotent.Howe.VacuumSheets

/-!
# A presentation by the given real compact group

The generators below use only the original group on the original
Schwartz space, together with the quantized Lie action.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι} {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)

variable {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X)

def nativeRelations : Submodule ℂ (vacuumPart P ⊗[ℂ] X) :=
  Submodule.span ℂ {z |
    (∃ A' : A.space.g, ∃ u x, Z.vacuumSourceLie A' u ⊗ₜ[ℂ] x + u ⊗ₜ[ℂ] M.D A' x = z) ∨
    (∃ k : A.native.K, ∃ u v : vacuumPart P, ∃ x,
      (P.ω.atPoint (1,k.val)).op u.val = v.val ∧
      v ⊗ₜ[ℂ] M.K (ClassicalLift.compactLift P.source.standard.line k) x - u ⊗ₜ[ℂ] x = z)}

variable {P Z} {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  (h : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)

include h in
theorem Model.VacuumMap.native_relations :
    (Z.relations M).map (TensorProduct.congr e (LinearEquiv.refl ℂ X)).toLinearMap =
      nativeRelations P Z M := by
  rw [Z.real_relations M (actual_sheets P.dual Z.chart.dual).1.sheets,
    Model.realRelations,nativeRelations,Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext z
  have hd (D : A.space.g) (p : Pol ι) :
      e (Z.omega D p) = Z.vacuumSourceLie D (e p) := h.derived 0 D.val p
  have hk (k : A.native.K) (p : Pol ι) :
      (P.ω.atPoint (1,k.val)).op (e p).val = (e (a (ClassicalLift.compactLift P.source.standard.line k) p)).val := by
    have he := h.native_compact.1 k (e p)
    rw [transfer_apply] at he
    exact he.symm
  constructor
  · rintro ⟨_,⟨D,p,x,rfl⟩|⟨g,p,x,rfl⟩,rfl⟩
    · exact .inl ⟨D,e p,x,by simp only [map_add,LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_tmul,LinearEquiv.refl_apply,hd]; rfl⟩
    obtain ⟨k,hk'⟩ := lift_onto P.source _ g
    refine .inr ⟨k,e p,_,x,hk k p,?_⟩
    simp only [map_sub,LinearEquiv.coe_toLinearMap,TensorProduct.congr_tmul,
      LinearEquiv.refl_apply,hk']
  rintro (⟨D,u,x,rfl⟩|⟨k,u,v,x,hv,rfl⟩)
  · obtain ⟨p,rfl⟩ := e.surjective u
    exact ⟨_,.inl ⟨D,p,x,rfl⟩,by simp only [map_add,LinearEquiv.coe_toLinearMap,
      TensorProduct.congr_tmul,LinearEquiv.refl_apply,hd]; rfl⟩
  obtain ⟨p,rfl⟩ := e.surjective u
  have he : e (a (ClassicalLift.compactLift P.source.standard.line k) p) = v := Subtype.ext ((hk k p).symm.trans hv)
  let g : (ClassicalLift.source S A).realCompact := ⟨ClassicalLift.compactLift P.source.standard.line k,k.prop⟩
  refine ⟨_,.inr ⟨g,p,x,rfl⟩,?_⟩
  simp only [g,map_sub,LinearEquiv.coe_toLinearMap,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,he]

include h in
theorem Model.VacuumMap.native_presentation : Z.vacuumRelations e M = nativeRelations P Z M :=
  (h.relations M).symm.trans (h.native_relations M)

end BMSZ.AC
