import CombUnipotent.AC.ThetaQuotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Functoriality of the balanced tensor and its compact quotient -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Analysis.SectionTen.Moment
open scoped Classical TensorProduct

variable {R S G H A M N L : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  {a : G → A → A} {u : G → M →+ M} {v : G → N →+ N} {w : G → L →+ L}
  {f : M →ₗ[R] N} {k : N →ₗ[R] L}
  (hf : ∀ g x, f (u g x) = v g (f x)) (hk : ∀ g x, k (v g x) = w g (k x))

variable (S A) in
/-- Extend the source map, retaining the other scalar action. -/
def tensorMap (f : M →ₗ[R] N) : A ⊗[R] M →ₗ[S] A ⊗[R] N where
  toFun := f.lTensor A
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y =>
      rw [TensorProduct.smul_tmul',LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,
        ← TensorProduct.smul_tmul']
      rfl

theorem tensorMap_tmul (x : A) (y : M) :
    tensorMap S A f (x ⊗ₜ[R] y) = x ⊗ₜ[R] f y := rfl

variable (S a) in
def transfer (hf : ∀ g x, f (u g x) = v g (f x)) : Theta R S a u →ₗ[S] Theta R S a v :=
  (diagonal R S a u).liftQ ((diagonal R S a v).mkQ.comp (tensorMap S A f)) (by
    apply diagonal_le
    intro g x y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,tensorMap_tmul,tensorMap_tmul,hf]
    exact diagonal_eq R S a v g x (f y))

theorem transfer_mk (z : A ⊗[R] M) :
    transfer S a hf ((diagonal R S a u).mkQ z) =
      (diagonal R S a v).mkQ (tensorMap S A f z) := rfl

theorem transfer_tmul (x : A) (y : M) :
    transfer S a hf ((diagonal R S a u).mkQ (x ⊗ₜ[R] y)) =
      (diagonal R S a v).mkQ (x ⊗ₜ[R] f y) := rfl

theorem transfer_equivariant (b : TargetMove R S H a) (h : H) (z : Theta R S a u) :
    transfer S a hf (b.action u h z) = b.action v h (transfer S a hf z) := by
  obtain ⟨z,rfl⟩ := (diagonal R S a u).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem transfer_onto (ho : Function.Surjective f) : Function.Surjective (transfer S a hf) := by
  intro z
  obtain ⟨z,rfl⟩ := (diagonal R S a v).mkQ_surjective z
  obtain ⟨z,rfl⟩ := LinearMap.lTensor_surjective A ho z
  exact ⟨(diagonal R S a u).mkQ z,rfl⟩

end BMSZ.AC.Commutative
