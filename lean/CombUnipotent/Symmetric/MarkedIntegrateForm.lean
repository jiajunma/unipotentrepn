import CombUnipotent.Annihilator.Coherent
import CombUnipotent.Annihilator.EigenBasis
import Mathlib.Data.Fintype.EquivFin

/-! # Extending a generator comparison from the real form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Continuation.Wall
attribute [local instance 100] LieRing.ofAssociativeRing

theorem complex_extension_at {D : LieData} {U : Type} [AddCommGroup U] [Module ℂ U]
    (p q : D.L →ₗ[ℂ] U) (Y X Z : D.L) (h : Y = X + Complex.I • Z) (hx : p X = q X)
    (hz : p Z = q Z) :
    p Y = q Y := by
  rw [h]
  simp only [map_add, map_smul, hx, hz]

theorem real_pullback_inverse {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    (S : RealSetting F) (e : D.L ≃ₗ⁅ℂ⁆ S.complex.L)
    (he : ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X)) (X : A.lie) :
    e.symm (S.identify.map (S.ι.diff X)) = F.j.map X := by
  rw [← he X]
  exact e.symm_apply_apply _

theorem real_pullback_generators {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    (S : RealSetting F) (e : D.L ≃ₗ⁅ℂ⁆ S.complex.L)
    (he : ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X)) (M : Fibre D.U)
    (d : S.complex.L →ₗ[ℂ] End ℂ M.V)
    (h : ∀ X, d (S.identify.map (S.ι.diff X)) = M.d (D.gen (F.j.map X))) (X : A.lie) :
    (d.comp e.toLinearEquiv.toLinearMap) (F.j.map X) = (M.d.toLinearMap.comp D.gen) (F.j.map X) := by
  change d (e (F.j.map X)) = M.d (D.gen (F.j.map X))
  rw [he X]
  exact h X

theorem enveloping_generator (D : LieData) {U : Type} [AddCommGroup U] [Module ℂ U]
    (r : D.L →ₗ⁅ℂ⁆ End ℂ U) (Y : D.L) :
    UniversalEnvelopingAlgebra.lift ℂ r (D.gen Y) = r Y := by exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ r Y

theorem reindexed_eigenvector {D : LieData} {B : Flag D} {M : Fibre D.U} {ι : Type}
    (b : Basis ι ℂ M.V) (ω : ι → B.Weight) (hb : B.EigenBasis b ω) {m : ℕ} (e : ι ≃ Fin m)
    (H : B.h) (j : Fin m) :
    M.d (D.gen H.val) ((b.reindex e) j) = ω (e.symm j) H • (b.reindex e) j := by
  rw [Basis.reindex_apply]
  exact hb (e.symm j) H

theorem diagonal_weights_of {D : LieData} {B : Flag D} (M : Fibre D.U) {m : ℕ}
    (b : Basis (Fin m) ℂ M.V) (w : Fin m → (⊤ : AddSubgroup B.Weight))
    (he : ∀ H : B.h, ∀ i, M.d (D.gen H.val) (b i) = (w i).val H • b i) :
    Flag.Roots.WeightsOf (B := B) ⊤ M (Finset.univ.val.map w) := by
  refine ⟨m, b, w, rfl, ?_⟩
  intro H i
  rw [he H i, sub_self]
  exact Submodule.zero_mem _

theorem label_multiplicity {ι W : Type} [Fintype ι] [DecidableEq W] (w : ι → W) (u : W) :
    (Finset.univ.val.map w).count u = (Finset.univ.filter (fun i ↦ w i = u)).card := by
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  simp [Finset.card, Finset.filter_val, Function.comp_def, eq_comm]

end BMSZ.Counting.Symmetric.Marked.Cartan
