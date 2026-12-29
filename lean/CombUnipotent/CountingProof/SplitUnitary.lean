import CombUnipotent.Unitary.HermitianClass

/-! # The Hermitian cases of Counting Definition 6.7

For a nondegenerate Hermitian space, the graph of an isometry from the positive
part to the negative part with reversed sign realizes the required null plane.
This includes the zero space. The unitary double cover uses the same form.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.TypeA.Induction Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- In types A and Ã, Definition 6.7 imposes no stability under a real structure. -/
def HermitianSplit (Q : Hermitian V) : Prop :=
  ∃ X : Submodule ℂ V, X ≤ Q.perp X ∧ 2 * finrank ℂ X = finrank ℂ V

def reverseForm (Q : Hermitian V) : Hermitian V where
  B x y := -Q.B x y
  add x y z := by simp [Q.add, add_comm]
  smul c x y := by simp [Q.smul]
  herm x y := by simp [Q.herm]

theorem hermitianSplit_iff [FiniteDimensional ℂ V] {Q : Hermitian V}
    (h : Isometry.Regular Q) :
    HermitianSplit Q ↔ (Q.indices ⊤).1 = (Q.indices ⊤).2 := by
  obtain ⟨s⟩ := Isometry.split h
  have hsum := s.assemble.finrank_eq
  rw [Module.finrank_prod] at hsum
  rw [← s.dims]
  change HermitianSplit Q ↔ finrank ℂ s.P = finrank ℂ s.U
  constructor
  · rintro ⟨X, hX, hx⟩
    have bound {Y : Submodule ℂ V} {δ : ℝ} (hy : Q.Definite δ Y) :
        finrank ℂ X + finrank ℂ Y ≤ finrank ℂ V := by
      have hd : Disjoint X Y := Submodule.disjoint_def.mpr fun x u v ↦ hy.ne v (hX u x u)
      rw [← Hermitian.dim_sup hd]
      exact Submodule.finrank_le _
    have hp := bound s.pos
    have hu := bound s.neg
    omega
  · intro hd
    have hr : (reverseForm Q).Definite 1 s.U := by
      intro x hx hn
      simpa [Hermitian.val, reverseForm] using s.neg x hx hn
    obtain ⟨e, he⟩ := Isometry.definite s.pos hr one_ne_zero hd
    let f : s.P →ₗ[ℂ] V := s.assemble.toLinearMap.comp
      (LinearMap.id.prod e.toLinearMap)
    have hf : Function.Injective f := fun _ _ hxy ↦
      congrArg Prod.fst (s.assemble.injective hxy)
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      change Q.B (s.assemble (x, e x)) (s.assemble (y, e y)) = 0
      rw [s.form]
      change Q.B x y + Q.B (e x) (e y) = 0
      rw [← he x y]
      exact neg_add_cancel _
    · rw [LinearMap.finrank_range_of_inj hf]
      omega

end BMSZ.Counting.Standard
