import CombUnipotent.Theory.PrincipalFlagComplete
import CombUnipotent.Theory.PrincipalFlagUnipotent

/-! # Recognition by the full upper triangular defining matrix -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

theorem stable (g : G) (hg : Preserves D F e g) : g ∈ minimal D F e := by
  rw [stabilizer]
  intro j
  have hi : Function.Injective (D.act g).val.toLinearMap := (D.act g).val.injective
  let u := Submodule.equivMapOfInjective (D.act g).val.toLinearMap hi (level F e j)
  let : FiniteDimensional ℂ (level F e j) := inferInstanceAs
    (FiniteDimensional ℂ ((cut e j).map F.inl))
  apply Submodule.eq_of_le_of_finrank_le _ u.finrank_eq.le
  rintro _ ⟨v,hv,rfl⟩
  exact hg j v hv

namespace Adapted
variable (A : Adapted F r) (e : Fin n ≃ Slots b)

theorem support (j : Slots b) (v : V) :
    v ∈ level F e j ↔ ∀ i, left j < i → (A.basis e).repr v i = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩ i hi
    rw [A.basis_apply,A.read_inl]
    rcases i with i|i|i
    · exact hx (e.symm i) (by rw [Equiv.apply_symm_apply]; exact left_lt.mp hi)
    · rfl
    rfl
  intro h
  simp only [A.basis_apply] at h
  refine ⟨fun i ↦ A.write e v (left (e i)),fun i hi ↦ h _ (left_lt.mpr hi),?_⟩
  apply (A.write e).injective
  rw [A.read_inl]
  funext i
  rcases i with i|i|i
  · change A.write e v (left (e (e.symm i))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · exact (h _ (left_middle j i)).symm
  exact (h _ (left_right j i)).symm

theorem recognition (D : Model C G) (g : G) (hr : r ≤ 1) :
    g ∈ minimal D F e ↔
      (LinearMap.toMatrix (A.basis e) (A.basis e) (D.act g).val.toLinearMap).IsUpperTriangular := by
  constructor
  · intro hg
    exact A.triangular (⟨g,hg⟩ : minimal D F e) hr
  intro ht
  apply stable
  intro j v hv
  rw [A.support e] at hv ⊢
  intro i hi
  have h := LinearMap.toMatrix_mulVec_repr (A.basis e) (A.basis e) (D.act g).val.toLinearMap v
  change (A.basis e).repr ((D.act g).val.toLinearMap v) i = 0
  rw [← h]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (left j) k with hk|hk
  · rw [hv k hk,mul_zero]
  exact mul_eq_zero_of_left (ht (show id k < id i from lt_of_le_of_lt hk hi)) _

end Adapted

end BMSZ.Theory.PrincipalFlag
