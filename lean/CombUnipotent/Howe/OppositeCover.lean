import CombUnipotent.Classical.HoweSwap
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.Annihilator

/-!
# Transport of a classical cover under simultaneous negation of B and L

The group, its projection and the vacuum are unchanged. The two
matrix Lie algebras have identical carriers, including the compact
directions, so no change of the group action is required.
-/

noncomputable section
namespace BMSZ.AC
open Module
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
theorem opposite_complex (Q : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) :
    g ∈ Q.opposite.complexK ↔ g ∈ Q.complexK := by
  rw [Q.opposite.mem_complexK,Q.mem_complexK]
  have e : g ∈ Q.opposite.isometryGroup ↔ g ∈ Q.isometryGroup := by
    change (∀ x y, -(Q.B (g x) (g y)) = -(Q.B x y)) ↔ _
    simp only [neg_inj]
    rfl
  simp only [e,opposite_S,map_neg,neg_inj]

def oppositeCover (s : Cover G Q) : Cover G Q.opposite where
  rep := s.rep
  compact g := (opposite_complex Q _).mpr (s.compact g)
  onto g hg := s.onto g ((opposite_complex Q _).mp hg)
  vacuum := s.vacuum

theorem ClassicalCover.opposite (h : ClassicalCover s) : ClassicalCover (oppositeCover s) :=
  ⟨h.sheets,h.faithful,h.square⟩

theorem opposite_lie (Q : ClassicalSpace V) (A : End ℂ V) :
    A ∈ Q.opposite.g ↔ A ∈ Q.g := by
  change (∀ x y, -(Q.B (A x) y) + -(Q.B x (A y)) = 0) ↔ _
  simp only [← neg_add,neg_eq_zero]
  rfl

def reverseLie (Q : ClassicalSpace V) : Q.g ≃ₗ[ℂ] Q.opposite.g where
  toFun a := ⟨a.val,(opposite_lie Q a.val).mpr a.prop⟩
  invFun a := ⟨a.val,(opposite_lie Q a.val).mp a.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem opposite_compact (Q : ClassicalSpace V) (A : End ℂ V) :
    A ∈ Q.opposite.k ↔ A ∈ Q.k := by
  have e : Q.opposite.theta A = Q.theta A := by
    ext x
    simp only [theta_apply,opposite_S,map_neg,neg_neg]
  rw [Q.opposite.mem_k,Q.mem_k,opposite_lie,e]

def HC.restore (M : HC (oppositeCover s) X) : HC s X where
  K := M.K
  D := M.D.comp (reverseLie Q).toLinearMap
  lie a b := M.lie (reverseLie Q a) (reverseLie Q b)
  cov g a x := M.cov g (reverseLie Q a) x
  reg := M.reg
  diff a := M.diff ⟨a.val,(opposite_compact Q _).mpr a.prop⟩

theorem HC.restore_simple {M : HC (oppositeCover s) X} (h : M.Irreducible) :
    M.restore.Irreducible := by
  refine ⟨h.1,fun U hu ↦ h.2 U ⟨hu.1,?_⟩⟩
  intro a
  obtain ⟨b,rfl⟩ := (reverseLie Q).surjective a
  exact hu.2 b

end BMSZ.AC
