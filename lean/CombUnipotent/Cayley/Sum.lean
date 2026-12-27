import CombUnipotent.Cayley.Level

/-! # Compatible triples on orthogonal sums with prescribed real multiplicities -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Blocks
open StringSpace Block BMSZ.Orbit.OrthogonalFamily Moment Moment.Strings

variable {C : ClassicalSpace V} {l : ℕ} (A : StringFamily C l)

def total : OrthogonalFamily C A.row :=
  ⟨fun i ↦ metric (A.M i).space i.val,A.sign,A.dot⟩

def triple : Normal (total A).space where
  H := A.H
  E := A.X
  F := A.F
  ef := LinearMap.ext fun x ↦ funext fun i ↦ StringSpace.ef (x i)
  he := LinearMap.ext fun x ↦ funext fun i ↦ StringSpace.he (x i)
  hf := LinearMap.ext fun x ↦ funext fun i ↦ StringSpace.hf (x i)
  h := ⟨A.real_H.skew,A.real_H.real⟩
  e := ⟨A.element.skew,A.element.real⟩
  f := ⟨A.real_F.skew,A.real_F.real⟩
  lh x := funext fun i ↦ antineutral (A.M i).space (x i)
  le x := funext fun i ↦ exchange (A.M i).space (x i)
  lf x := funext fun i ↦ exchange' (A.M i).space (x i)

theorem identity : Conjugate (total A).space A.family.space (triple A).E A.X
    (LinearEquiv.refl ℂ A.module) :=
  ⟨⟨rfl,rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩,fun _ ↦ rfl⟩

theorem read : (triple A).e.read l = A.element.read l :=
  (identity A).read _ _ l

theorem components : (triple A).X = sumMap (M := A.row) (fun i ↦ T i.val) := rfl

def embed (i : Fin l) : (A.M i).V →ₗ[ℂ] A.module :=
  (LinearMap.single ℂ A.row i) ∘ₗ crest i.val

theorem level (i : Fin l) (x : (A.M i).V) :
    embed A i x ∈ Orbit.level (triple A).X i.val := by
  obtain ⟨ha,y,hy⟩ := belongs (A.M i).space i.val x
  have hz : T i.val (crest i.val x) = 0 := ha
  refine ⟨?_,Pi.single i y,?_⟩
  · change (triple A).X (embed A i x) = 0
    rw [components,embed,comp_apply,LinearMap.single_apply,sum_single,hz,Pi.single_zero]
  · rw [components,pow_single,hy,embed,comp_apply,LinearMap.single_apply]

theorem independent (i : Fin l) (x : (A.M i).V)
    (h : embed A i x ∈ Orbit.level (triple A).X (i.val+1)) : x = 0 := by
  obtain ⟨y,hy⟩ := h.2
  have hp (k : ℕ) : ((triple A).X ^ k) y i = (T i.val ^ k) (y i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact congrArg (T i.val) ih
  have he := congrFun hy i
  rw [hp,Block.killed (A.M i).space,LinearMap.zero_apply,embed,comp_apply,
    LinearMap.single_apply,Pi.single_eq_same] at he
  exact Block.injective i.val (he.symm.trans (map_zero _).symm)

end Blocks

end BMSZ.Cayley
