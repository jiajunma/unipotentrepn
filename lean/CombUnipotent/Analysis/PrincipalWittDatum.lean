import CombUnipotent.Analysis.PrincipalWittVector

/-!
# A real vector space with a symplectic form and right quaternionic multipliers

Only the linear algebraic axioms used in the singular-vector argument
are required. In particular there is no classification input.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt

structure Datum (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  dot : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  symm : ∀ x y, dot x y = dot y x
  pos : ∀ x, x ≠ 0 → 0 < dot x x
  J : X →ₗ[ℝ] X
  sq : ∀ x, J (J x) = -x
  iso : ∀ x y, dot (J x) (J y) = dot x y
  R : Quat → X →ₗ[ℝ] X

namespace Datum
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Datum X)

abbrev End (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] X

structure Good (p : End X × End X) : Prop where
  left : ∀ x, p.2 (p.1 x) = x
  right : ∀ x, p.1 (p.2 x) = x
  skew : ∀ x y, A.dot (p.1 x) (A.J (p.1 y)) = A.dot x (A.J y)
  comm : ∀ q x, p.1 (A.R q x) = A.R q (p.1 x)

abbrev G := {p : End X × End X // A.Good p}

instance : CoeFun A.G (fun _ ↦ X → X) := ⟨fun g ↦ g.val.1⟩

theorem ext {g h : A.G} (he : ∀ x, g x = h x) : g = h := by
  apply Subtype.ext
  apply Prod.ext
  · exact ContinuousLinearMap.ext he
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    calc
      _ = g.val.2 (h.val.1 (h.val.2 x)) := by rw [h.property.right]
      _ = _ := by rw [← show g.val.1 (h.val.2 x) = h.val.1 (h.val.2 x) from he _,g.property.left]

instance : Group A.G where
  one := ⟨(.id ℝ X,.id ℝ X),⟨fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩
  mul g h := ⟨(g.val.1.comp h.val.1,h.val.2.comp g.val.2),by
    constructor
    · intro x; simp only [ContinuousLinearMap.comp_apply,g.property.left,h.property.left]
    · intro x; simp only [ContinuousLinearMap.comp_apply,g.property.right,h.property.right]
    · intro x y; simp only [ContinuousLinearMap.comp_apply,g.property.skew,h.property.skew]
    · intro q x; simp only [ContinuousLinearMap.comp_apply,g.property.comm,h.property.comm]⟩
  inv g := ⟨g.val.swap,by
    refine ⟨g.property.right,g.property.left,?_,?_⟩
    · intro x y
      exact (g.property.skew (g.val.2 x) (g.val.2 y)).symm.trans
        (by rw [g.property.right,g.property.right])
    · intro q x
      exact (g.property.left (A.R q (g.val.2 x))).symm.trans
        (by rw [g.property.comm,g.property.right];rfl) |>.symm⟩
  one_mul _ := A.ext (fun _ ↦ rfl)
  mul_one _ := A.ext (fun _ ↦ rfl)
  mul_assoc _ _ _ := A.ext (fun _ ↦ rfl)
  inv_mul_cancel g := A.ext g.property.left

@[simp] theorem one_apply (x : X) : (1 : A.G) x = x := rfl

theorem mul_apply (g h : A.G) (x : X) : (g*h) x = g (h x) := rfl

@[simp] theorem inv_apply (g : A.G) (x : X) : g⁻¹ (g x) = x := g.property.left x
@[simp] theorem apply_inv (g : A.G) (x : X) : g (g⁻¹ x) = x := g.property.right x

theorem skew (g : A.G) (x y : X) : A.dot (g x) (A.J (g y)) = A.dot x (A.J y) :=
  g.property.skew _ _

theorem comm (g : A.G) (q : Quat) (x : X) : g (A.R q x) = A.R q (g x) :=
  g.property.comm _ _

def K : Subgroup A.G where
  carrier := {g | ∀ x y, A.dot (g x) (g y) = A.dot x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := (hg (g⁻¹ x) (g⁻¹ y)).symm.trans (by rw [A.apply_inv,A.apply_inv])

theorem mem_K (g : A.G) : g ∈ A.K ↔ ∀ x y, A.dot (g x) (g y) = A.dot x y := Iff.rfl

end Datum
end BMSZ.Analysis.Principal.Model.Witt
