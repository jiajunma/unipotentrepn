import CombUnipotent.Theory.FineCWCosets

/-! # The determinant extension and its split coordinate at the identity -/

noncomputable section

namespace BMSZ.Theory.FineCW
open BMSZ.Orbit
open FineExterior (Regular)
open Analysis.SectionTen.InductionStep
open scoped Classical

variable {G : Type} [Group G] (δ : G →* ℂ)
variable (Y : Action δ.ker)

/-- Induction in finite coset coordinates, normalized by the
identity representative on the determinant-one coset. -/
def induced : Action G where
  V := Index δ → Y.V
  act := {
    toFun g := {
      toFun x c := Y.act (cocycle δ g c) (x (shift δ g c))
      map_add' x y := by
        funext c
        exact map_add _ _ _
      map_smul' a x := by
        funext c
        exact map_smul _ _ _ }
    map_one' := by
      apply LinearMap.ext
      intro x
      funext c
      change Y.act (cocycle δ 1 c) (x (shift δ 1 c)) = x c
      rw [shift_one,cocycle_one,map_one]
      rfl
    map_mul' g k := by
      apply LinearMap.ext
      intro x
      funext c
      change Y.act (cocycle δ (g*k) c) (x (shift δ (g*k) c)) = _
      rw [shift_mul,cocycle_mul,map_mul]
      rfl }
  cont g := continuous_pi fun c ↦ (Y.cont (cocycle δ g c)).comp (continuous_apply _)

def includeOrigin : Y.V →L[ℂ] (induced δ Y).V :=
  ContinuousLinearMap.pi fun c : Index δ ↦
    if c = origin δ then ContinuousLinearMap.id ℂ _ else 0

def readOrigin : (induced δ Y).V →L[ℂ] Y.V := ContinuousLinearMap.proj (origin δ)

theorem left : Function.LeftInverse (readOrigin δ Y) (includeOrigin δ Y) := by
  intro y
  change (if origin δ = origin δ then ContinuousLinearMap.id ℂ _ else 0) y = y
  rw [ite_eq_left rfl]
  rfl

theorem intertwines (g : δ.ker) (y : Y.V) :
    includeOrigin δ Y (Y.act g y) = (induced δ Y).act g.val (includeOrigin δ Y y) := by
  funext c
  change (if c = origin δ then ContinuousLinearMap.id ℂ _ else 0) (Y.act g y) =
    Y.act (cocycle δ g.val c) (includeOrigin δ Y y (shift δ g.val c))
  rw [shift_even]
  by_cases hc : c = origin δ
  · subst c
    rw [cocycle_even,ite_eq_left rfl]
    exact congrArg (Y.act g) (left δ Y y).symm
  rw [ite_eq_right hc]
  change (0 : Y.V) = Y.act _ ((if c = origin δ then ContinuousLinearMap.id ℂ _ else 0) y)
  rw [ite_eq_right hc]
  exact (map_zero _).symm

end BMSZ.Theory.FineCW
