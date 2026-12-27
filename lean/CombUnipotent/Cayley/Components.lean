import CombUnipotent.Cayley.Evaluation
import CombUnipotent.Cayley.Sum

/-! # Projection to the matching string in a family of sl₂ blocks -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ}
open BMSZ.Orbit.OrthogonalFamily
variable (A : StringFamily C l)

def project (i : Fin l) (f : Mult (Blocks.triple A) n) :
    Mult (Block.standard (A.M i).space i.val) n :=
  ⟨(LinearMap.proj i).comp f.val,(mem_iff _).mpr
    ⟨fun x ↦ congrFun (on_H f x) i,fun x ↦ congrFun (on_E f x) i,
      fun x ↦ congrFun (on_F f x) i⟩⟩

theorem off (i : Fin l) (h : i.val ≠ n) (f : Mult (Blocks.triple A) n) (x : Std n) :
    f.val x i = 0 := by
  have := different (A.M i).space h
  exact congrArg (fun g ↦ g.val x) (Subsingleton.elim (project A i f) 0)

def includeMap (i : Fin l) (x : (A.M i).V) : Mult (Blocks.triple A) i.val := by
  refine ⟨(LinearMap.single ℂ A.row i).comp (pure i.val x), (mem_iff _).mpr ?_⟩
  refine ⟨?_,?_,?_⟩
  all_goals
    intro u
    simp only [Blocks.triple,StringFamily.H,StringFamily.X,StringFamily.F,comp_apply,
      LinearMap.single_apply,sum_single,pure_H,pure_E,pure_F]

theorem include_apply (i : Fin l) (x : (A.M i).V) (u : Std i.val) :
    (includeMap A i x).val u = Pi.single i (pure i.val x u) := rfl

theorem project_include (i : Fin l) (x : (A.M i).V) :
    project A i (includeMap A i x) = string (A.M i).space i.val x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  change (includeMap A i x).val u i = pure i.val x u
  rw [include_apply,Pi.single_eq_same]

theorem project_injective (i : Fin l) :
    Function.Injective (fun f : Mult (Blocks.triple A) i.val ↦ project A i f) := by
  intro f g he
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  funext j
  by_cases h : j = i
  · subst j
    exact congrArg (fun r ↦ r.val u) he
  have hn : j.val ≠ i.val := fun ht ↦ h (Fin.ext ht)
  rw [off A j hn,off A j hn]

def atLength (i : Fin l) : (A.M i).V ≃ₗ[ℂ] Mult (Blocks.triple A) i.val where
  toFun := includeMap A i
  invFun f := (string (A.M i).space i.val).symm (project A i f)
  left_inv x := by simp only [project_include,LinearEquiv.symm_apply_apply]
  right_inv f := project_injective A i (by simp only [project_include,LinearEquiv.apply_symm_apply])
  map_add' x y := by
    apply project_injective A i
    change project A i (includeMap A i (x+y)) =
      project A i (includeMap A i x) + project A i (includeMap A i y)
    rw [project_include,project_include,project_include,map_add]
  map_smul' c x := by
    apply project_injective A i
    change project A i (includeMap A i (c • x)) = c • project A i (includeMap A i x)
    rw [project_include,project_include,map_smul]


theorem atLength_apply (i : Fin l) (x : (A.M i).V) (u : Std i.val) :
    (atLength A i x).val u = Pi.single i (pure i.val x u) := rfl

end St

end BMSZ.Cayley
