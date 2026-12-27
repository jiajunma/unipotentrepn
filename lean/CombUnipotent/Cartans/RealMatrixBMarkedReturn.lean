import CombUnipotent.Cartans.RealMatrixBMarkedClasses

/-! # Every returning permutation is induced by an actual SO element, unique modulo the torus -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

variable (x : Marked C pos e o) (u : Stab x.param)

def returning : N t s r A := conjugator (Chamber.covariant o pos) x.param u

omit [DecidableEq A] in
theorem returns_family : Conjugate (returning x u) (x.cross u.val).param x.param :=
  returns (Chamber.covariant o pos) x.param u

theorem returning_matrix :
    ∃ f : V ≃ₗ[ℂ] V, (x.cross u.val).relatedBy x f ∧ LinearMap.det f.toLinearMap = 1 ∧
      matrixOf (x.place.P.transfer f) = representative (returning x u) 1 := by
  let g := returning x u
  have hh := returns_family x u
  have hs := representative_special (if pos then 1 else -1) g 1
  have he : ∃ f : V ≃ₗ[ℂ] V, (x.cross u.val).relatedBy x f ∧
      matrixOf (x.place.P.transfer f) = representative g 1 := by
    refine actual_of_matrix (x := x.cross u.val) (y := x) hs (representative_normalizes g 1)
      ((transports_iff g 1 _ _).mpr hh.1) ?_
    intro ν z w hw
    rw [hh.2,(RealMatrix.intertwines_iff g 1 z w).mp hw]
    rfl
  obtain ⟨f,hf,hm⟩ := he
  exact ⟨f,hf,by rw [← x.place.P.transfer_det f,← matrixOf_det,hm,hs.2.1],hm⟩

theorem unique_return {f : V ≃ₗ[ℂ] V} (hf : (x.cross u.val).relatedBy x f)
    (hd : LinearMap.det f.toLinearMap = 1) :
    ∃! z, matrixOf (x.place.P.transfer f) = representative (returning x u) z := by
  have hs := (so_iff pos _).mp
    ⟨(x.place.P.transfer_det f).trans hd,x.place.P.transfer_real hf.1.real⟩
  obtain ⟨⟨g,z⟩,hm,_⟩ := (odd_normalizer _ _).mp
    ⟨hs,through_normalizes x.place x.place hf.1⟩
  have hp : transports (matrixOf (x.place.P.transfer f)) (x.cross u.val).param.chart x.param.chart :=
    from_lines hf.2.1
  rw [hm,transports_iff] at hp
  have he : g = returning x u := CartanB.realIncl_injective
    (mul_right_cancel (hp.symm.trans (returns_family x u).1))
  subst g
  exact ⟨z,hm,fun _ hz ↦ (representative_inj (hz.symm.trans hm)).2⟩

end BMSZ.Counting.RealMatrix.TypeBModel
