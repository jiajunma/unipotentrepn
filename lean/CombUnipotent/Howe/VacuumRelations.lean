import CombUnipotent.Howe.VacuumCompact
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Equality of the actual tensor relation spaces

Construct the relations on the second space from its own compact
action and its own Lie operators. An intertwining isomorphism carries
the polynomial relations onto these relations in both directions.
-/

noncomputable section
namespace BMSZ.AC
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

def tensorRelations (M : HC s X) (r : G →* Module.End ℂ Y) (D : Q.g → Module.End ℂ Y) :
    Submodule ℂ (Y ⊗[ℂ] X) :=
  Submodule.span ℂ {z |
    (∃ A : Q.g, ∃ u x, D A u ⊗ₜ[ℂ] x + u ⊗ₜ[ℂ] M.D A x = z) ∨
    (∃ g u x, r g u ⊗ₜ[ℂ] M.K g x - u ⊗ₜ[ℂ] x = z)}

namespace Model
variable (Z : Model s t α β b) (M : HC s X)
  (r : G →* Module.End ℂ Y) (D : Q.g → Module.End ℂ Y)
  (e : Pol ι ≃ₗ[ℂ] Y) (hk : ∀ g p, e (a g p) = r g (e p))
  (hd : ∀ A p, e (Z.omega A p) = D A (e p))

include hk hd in
theorem transport_relations :
    (Z.relations M).map (TensorProduct.congr e (LinearEquiv.refl ℂ X)).toLinearMap =
      tensorRelations M r D := by
  rw [relations,tensorRelations,Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext z
  constructor
  · rintro ⟨_,⟨A,p,x,rfl⟩|⟨g,p,x,rfl⟩,rfl⟩
    · exact .inl ⟨A,e p,x,by simp only [map_add,LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_tmul,LinearEquiv.refl_apply,hd]⟩
    exact .inr ⟨g,e p,x,by simp only [map_sub,LinearEquiv.coe_toLinearMap,
      TensorProduct.congr_tmul,LinearEquiv.refl_apply,hk]⟩
  rintro (⟨A,u,x,rfl⟩|⟨g,u,x,rfl⟩)
  · obtain ⟨p,rfl⟩ := e.surjective u
    exact ⟨_,.inl ⟨A,p,x,rfl⟩,by simp only [map_add,LinearEquiv.coe_toLinearMap,
      TensorProduct.congr_tmul,LinearEquiv.refl_apply,hd]⟩
  obtain ⟨p,rfl⟩ := e.surjective u
  exact ⟨_,.inr ⟨g,p,x,rfl⟩,by simp only [map_sub,LinearEquiv.coe_toLinearMap,
    TensorProduct.congr_tmul,LinearEquiv.refl_apply,hk]⟩

include hk hd in
def transport_quotient :
    Z.Full M ≃ₗ[ℂ] (Y ⊗[ℂ] X) ⧸ tensorRelations M r D :=
  Submodule.Quotient.equiv _ _ _ (Z.transport_relations M r D e hk hd)

theorem transport_quotient_apply (p : Pol ι) (x : X) :
    Z.transport_quotient M r D e hk hd (Z.q M p x) =
      (tensorRelations M r D).mkQ (e p ⊗ₜ[ℂ] x) := rfl

end Model
end BMSZ.AC
