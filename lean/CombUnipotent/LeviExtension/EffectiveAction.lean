import CombUnipotent.LeviExtension.EffectiveColumns
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # Changing the matrix coordinates over the regular coefficient algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S] [Ring X] [Algebra ℂ X]

def act (S : Type) [CommRing S] [Algebra ℂ S] (e : X ≃ₐ[ℂ] X) :
    S ⊗[ℂ] X →ₐ[ℂ] S ⊗[ℂ] X :=
  Algebra.TensorProduct.map (AlgHom.id ℂ S) e.toAlgHom

theorem act_pure (e : X ≃ₐ[ℂ] X) (s : S) (x : X) :
    act S e (s ⊗ₜ[ℂ] x) = s ⊗ₜ[ℂ] e x := rfl

theorem act_inverse (e : X ≃ₐ[ℂ] X) (u : S ⊗[ℂ] X) :
    act S e.symm (act S e u) = u := by
  induction u with
  | tmul => rw [act_pure,act_pure,AlgEquiv.symm_apply_apply]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

theorem act_smul (e : X ≃ₐ[ℂ] X) (c : S) (u : S ⊗[ℂ] X) :
    act S e (c • u) = c • act S e u := by
  induction u with
  | tmul => rw [TensorProduct.smul_tmul',act_pure,act_pure,TensorProduct.smul_tmul']
  | add _ _ hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem read_act {ι : Type} [Fintype ι] (b : Basis ι ℂ X) (e : X ≃ₐ[ℂ] X)
    (l : Dual ℂ X) (u : S ⊗[ℂ] X) :
    read l (act S e u) = ∑ i, algebraMap ℂ S (l (e (b i))) * read (b.coord i) u := by
  conv_lhs => rw [expand b u,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [act_pure,read_pure,Algebra.smul_def]

theorem inside.act [FiniteDimensional ℂ X] {T : Subalgebra ℂ (G → S)}
    {u : G → S ⊗[ℂ] X} (hu : inside T u) {e : G → X ≃ₐ[ℂ] X}
    (he : ∀ l : Dual ℂ X, ∀ x, (fun g ↦ algebraMap ℂ S (l (e g x))) ∈ T) :
    inside T (fun g ↦ Effective.act S (e g) (u g)) := by
  intro l
  let b := Module.finBasis ℂ X
  simp only [read_act b,← Finset.sum_fn]
  exact Subalgebra.sum_mem _ fun i _ ↦ T.mul_mem (he l _) (hu _)

end BMSZ.Theory.LeviExtension.Effective
