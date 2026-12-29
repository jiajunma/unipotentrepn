import CombUnipotent.Analysis.IntegralThetaAction

/-! # Passing a source quotient through the commutative theta lift -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Analysis.SectionTen.Moment TensorProduct
open scoped Classical TensorProduct

variable {R S G H A M : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] {a : G → A → A} {u : G → M →+ M}
  {U : Submodule R M} (h : Stable u U)

variable (a) (S)

/-- Project the second tensor factor without changing the target action. -/
def tensorProjection (U : Submodule R M) : A ⊗[R] M →ₗ[S] A ⊗[R] (M ⧸ U) where
  toFun := U.mkQ.lTensor A
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y => rw [smul_tmul',LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,← smul_tmul']; rfl

def project : Theta R S a u →ₗ[S] Theta R S a h.modulo :=
  let p := (diagonal R S a h.modulo).mkQ.comp (tensorProjection S U)
  (diagonal R S a u).liftQ p (by
    apply diagonal_le
    intro g x y
    exact diagonal_eq R S a h.modulo g x (U.mkQ y))

theorem project_tmul (x : A) (y : M) :
    project (h := h) (a := a) (S := S) ((diagonal R S a u).mkQ (x ⊗ₜ[R] y)) =
      (diagonal R S a h.modulo).mkQ (x ⊗ₜ[R] U.mkQ y) := rfl

variable {S a} (b : TargetMove R S H a)

theorem project_equivariant (k : H) (z : Theta R S a u) :
    project (h := h) (a := a) (S := S) (b.action u k z) =
      b.action h.modulo k (project (h := h) (a := a) (S := S) z) := by
  obtain ⟨z,rfl⟩ := (diagonal R S a u).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

end BMSZ.AC.Commutative
