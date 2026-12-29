import CombUnipotent.Howe.DualFinite
import CombUnipotent.Howe.ClosedImages

/-!
# The graph of the transpose in the prescribed smooth duals

Compact finite witnesses give a dense first projection. Strictness
makes that projection open and surjective, without a choice of
growth exponent on the dual.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

def transposeGraph (J : Pairing X.V U.V) (B : Pairing Y.V V.V) :
    Submodule ℂ (V.V × U.V) where
  carrier := {z | ∀ x, J x z.2 = B (f x) z.1}
  zero_mem' := fun _ ↦ (map_zero _).trans (map_zero _).symm
  add_mem' := by
    intro z w hz hw x
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (hz x) (hw x)).trans (map_add _ _ _).symm)
  smul_mem' := by
    intro c z hz x
    exact (map_smul _ c _).trans ((congrArg (c • ·) (hz x)).trans (map_smul _ c _).symm)

include a b

theorem graph_closed : IsClosed (transposeGraph f J B : Set (V.V × U.V)) := by
  have e : (transposeGraph f J B : Set (V.V × U.V)) =
      ⋂ x : X.V, {z | J x z.2 = B (f x) z.1} := by
    ext z
    rw [Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun x ↦ isClosed_eq
    (a.pairing.continuous.comp (continuous_const.prodMk continuous_snd))
    (b.pairing.continuous.comp (continuous_const.prodMk continuous_fst))

include hf

theorem graph_stable (g : A.G) (v : V.V) (u : U.V) (h : (v,u) ∈ transposeGraph f J B) :
    (V.act g v,U.act g u) ∈ transposeGraph f J B := by
  intro x
  change J x (operators U g u) = B (f x) (operators V g v)
  rw [a.pairing.adjoint,b.pairing.adjoint]
  exact (h _).trans (congrArg (fun y ↦ B y v) (hf g⁻¹ x))

theorem graph_first :
    Function.Surjective (fun z : transposeGraph f J B ↦ z.val.1) ∧
    IsOpenMap (fun z : transposeGraph f J B ↦ z.val.1) := by
  apply strict_projections d V b.right U a.right _ (graph_closed a b f) (graph_stable a b f hf)
  intro v
  refine closure_mono ?_ (b.right.toSmoothModerate.compact_dense v)
  intro w hw
  obtain ⟨u,hu⟩ := finite_transpose a b f hf hw
  exact ⟨⟨(w,u),hu⟩,rfl⟩

theorem transpose_exists (v : V.V) : ∃ u, ∀ x, J x u = B (f x) v := by
  obtain ⟨z,rfl⟩ := (graph_first a b f hf).1 v
  exact ⟨z.val.2,z.prop⟩

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
