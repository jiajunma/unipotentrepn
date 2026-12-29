import CombUnipotent.AC.ThetaQuotient

/-! # Removing source relations already killed in the full tensor quotient -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Analysis.SectionTen.Moment TensorProduct
open scoped Classical TensorProduct

variable {R S G H A M : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] {a : G → A → A} {u : G → M →+ M}
  {U : Submodule R M} (h : Stable u U)

variable (a) (S)
variable (hz : ∀ x y, y ∈ U → (diagonal R S a u).mkQ (x ⊗ₜ[R] y) = 0)

/-- The inverse comes from tensoring the quotient of the source. -/
def recover : Theta R S a h.modulo →ₗ[S] Theta R S a u :=
  let p := Image.push U (diagonal R S a u).mkQ hz
  (diagonal R S a h.modulo).liftQ p (by
    apply diagonal_le
    intro g x y
    obtain ⟨y,rfl⟩ := U.mkQ_surjective y
    exact diagonal_eq R S a u g x y)

theorem recover_tmul (x : A) (y : M) :
    recover (h := h) (a := a) (S := S) hz
      ((diagonal R S a h.modulo).mkQ (x ⊗ₜ[R] U.mkQ y)) =
      (diagonal R S a u).mkQ (x ⊗ₜ[R] y) := rfl

def quotientEquiv : Theta R S a u ≃ₗ[S] Theta R S a h.modulo := by
  let p := project (h := h) (a := a) (S := S)
  let q := recover (h := h) (a := a) (S := S) hz
  refine LinearEquiv.ofLinearMap p q ?_ ?_
  · apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (diagonal R S a h.modulo).mkQ_surjective z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => obtain ⟨y,rfl⟩ := U.mkQ_surjective y; rfl
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (diagonal R S a u).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

end BMSZ.AC.Commutative
