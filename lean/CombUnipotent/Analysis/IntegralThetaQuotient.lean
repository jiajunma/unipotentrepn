import CombUnipotent.Analysis.IntegralThetaImage

/-! # Right exactness over the source ring with the target-ring action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

namespace Image

section

variable (L : Submodule R M) (q : A ⊗[R] M →ₗ[S] N)
  (hz : ∀ x y, y ∈ L → q (x ⊗ₜ[R] y) = 0)

abbrev tensorLower := (TensorProduct.map (LinearMap.id : A →ₗ[R] A) L.subtype).range

include hz in
theorem kills : (tensorLower (A := A) L).toAddSubgroup ≤ q.toAddMonoidHom.ker := by
  rintro _ ⟨z,rfl⟩
  change q (TensorProduct.map _ _ z) = 0
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact hz x y.val y.prop
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

def pushAdd (hz : ∀ x y, y ∈ L → q (x ⊗ₜ[R] y) = 0) : A ⊗[R] (M ⧸ L) →+ N :=
  (QuotientAddGroup.lift (tensorLower L).toAddSubgroup q.toAddMonoidHom (kills L q hz)).comp
    (tensorQuotientEquiv A L).toLinearMap.toAddMonoidHom

theorem pushAdd_mk : ∀ x y, pushAdd L q hz (x ⊗ₜ[R] L.mkQ y) = q (x ⊗ₜ[R] y) :=
  fun _ _ ↦ rfl

def push (hz : ∀ x y, y ∈ L → q (x ⊗ₜ[R] y) = 0) : A ⊗[R] (M ⧸ L) →ₗ[S] N where
  toFun := pushAdd L q hz
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨y,rfl⟩ := L.mkQ_surjective y
      rw [smul_tmul',pushAdd_mk,pushAdd_mk,← smul_tmul',map_smul]
      rfl
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem push_mk (x : A) (y : M) : push L q hz (x ⊗ₜ[R] L.mkQ y) = q (x ⊗ₜ[R] y) := rfl

theorem push_onto (ho : Function.Surjective q) : Function.Surjective (push L q hz) := by
  intro y
  obtain ⟨z,rfl⟩ := ho y
  exact ⟨(tensorQuotientEquiv A L).symm ((tensorLower L).mkQ z),by
    exact congrArg (QuotientAddGroup.lift _ _ (kills L q hz))
      ((tensorQuotientEquiv A L).apply_symm_apply ((tensorLower L).mkQ z))⟩

end

variable (p : A ⊗[R] M →ₗ[S] N) (I : Ideal R) (n : ℕ)

def graded : A ⊗[R] Layer M I n →ₗ[S] Piece p I n :=
  push _ (toPiece p I n) (toPiece_zero p I n)

theorem graded_mk (x : A) (y : power M I n) :
    graded p I n (x ⊗ₜ[R] (multiple _ I).mkQ y) = toPiece p I n (x ⊗ₜ[R] y) := rfl

theorem graded_onto : Function.Surjective (graded p I n) :=
  push_onto _ _ _ (toPiece_onto p I n)

end Image

end BMSZ.Analysis.SectionTen.Moment
