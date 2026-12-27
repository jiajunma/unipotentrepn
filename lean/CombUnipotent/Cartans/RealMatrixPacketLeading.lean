import CombUnipotent.Cartans.RealMatrixPacketAdjoint

/-! # The exact coefficient on each induced summand -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open DirectSum

theorem line_action {W : Type} [Group W] [Finite W] (L : Cartans.Line W)
    (w : W) (x : L.Points) :
    L.induced w (L.cosetBasis x) = L.sign (L.factor w x) • L.cosetBasis (L.move w x) := by
  rw [L.coset_basis_apply, L.coset_basis_apply, ← L.coset_vector_right, L.factor_spec]
  exact (ind_mk _ _ _ _ _).trans (by rw [mul_inv_rev])

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)

theorem exact_action (w : T.ambient) (x : T.Space) :
    T.standardModule w (T.sumBasis x) = T.scalar w x • T.sumBasis (T.shift w x) := by
  obtain ⟨i,x⟩ := x
  change lmap (fun i : T.C ↦ (T.row i).line.induced w) (T.sumBasis ⟨i,x⟩) =
    (T.row i).line.sign ((T.row i).line.factor w x) • T.sumBasis ⟨i,(T.row i).line.move w x⟩
  erw [T.sum_basis_apply_row i x,T.sum_basis_apply_row,lmap_lof,line_action,map_smul]

theorem exact_basis (h : T.IntegralModule ρ) :
    ∃ b : Basis T.Space ℂ V, ∀ g x,
      ρ g (b x) = T.scalar (T.incl g) x • b (T.shift (T.incl g) x) := by
  obtain ⟨e⟩ := h
  refine ⟨T.sumBasis.map e.symm.toLinearEquiv, fun g x ↦ ?_⟩
  rw [Basis.map_apply, Basis.map_apply, ← map_smul, ← T.exact_action]
  exact (LinearMap.congr_fun (e.symm.1.2 g) _).symm

end BMSZ.Counting.Cartans.OrbitTable
