import CombUnipotent.Cartans.RealMatrixMarkedAction
import CombUnipotent.Cartans.RealFrameDTable

/-! # The genuine returning element of the real normalizer on a marked Cartan -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n}

variable [Fintype B] [Fintype G]

open Cartans Symbols Continuation

theorem return_iff (x : Marked ω e o) (u : Wreath.joint B G) :
    u ∈ Physical x.param ↔ Related (x.cross u) x := marked_fixed x u

theorem returning_matrix (x : Marked ω e o) (u : Physical x.param) :
    ∃ f : V ≃ₗ[ℂ] V, Sends C f x.group x.group ∧ LinearMap.det f.toLinearMap = 1 ∧
      (x.cross u.val).sameLines x f ∧ (x.cross u.val).sameCharacter x f ∧
      matrixOf (x.place.P.transfer f) = representative (physicalLift x.param u).val 1 := by
  let g := (physicalLift x.param u).val
  obtain ⟨f,hf,he⟩ := realize_matrix x.place x.place
    (representative_orthogonal g 1) (representative_normalizes g 1)
  have hc : carries (matrixOf ((x.cross u.val).place.through x.place f))
      (x.cross u.val).param x.param := by
    change carries (matrixOf (x.place.through x.place f)) (u.val.val • x.param) x.param
    rw [he,carries_iff]
    exact lift_returns x.param u
  obtain ⟨hl,hc'⟩ := (full_test (x := x.cross u.val) (y := x) hf).mp hc
  exact ⟨f,hf,volume_det (x := x.cross u.val) (y := x) hf hc,hl,hc',he⟩

theorem unique_return (x : Marked ω e o) (u : Physical x.param) {f : V ≃ₗ[ℂ] V}
    (hf : Sends C f x.group x.group) (hl : (x.cross u.val).sameLines x f)
    (hc : (x.cross u.val).sameCharacter x f) :
    ∃! z, matrixOf (x.place.P.transfer f) = representative (physicalLift x.param u).val z := by
  have hm := (full_test (x := x.cross u.val) (y := x) hf).mpr ⟨hl,hc⟩
  obtain ⟨⟨g,z⟩,he,_⟩ := (normalizer _).mp
    ⟨through_orthogonal x.place x.place hf.real,through_normalizes x.place x.place hf⟩
  change carries (matrixOf (x.place.through x.place f)) (u.val.val • x.param) x.param at hm
  rw [he,carries_iff] at hm
  have hg : g = (physicalLift x.param u).val := CartanD.incl_injective
    (mul_right_cancel (hm.1.symm.trans (lift_returns x.param u).1))
  subst g
  exact ⟨z,he,fun _ hz ↦ (representative_inj (hz.symm.trans he)).2⟩

end BMSZ.Counting.RealMatrix.TypeDModel
