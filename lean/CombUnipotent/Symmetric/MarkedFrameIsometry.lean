import CombUnipotent.Symmetric.MarkedUnitaryTransport
import CombUnipotent.CountingProof.StandardProduct

/-! # Compare adapted bases in different Hermitian spaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Orbit BMSZ.TypeA.Induction
open scoped ComplexConjugate

variable {n : ℕ} {x : Marked n} {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X : UnitaryData V} {Y : UnitaryData W}
  {B : Basis (Fin n) ℂ V} {C : Basis (Fin n) ℂ W}

theorem preserves_of_basis (B : Basis (Fin n) ℂ V) {e : V ≃ₗ[ℂ] W}
    (h : ∀ i j, Y.form.B (e (B i)) (e (B j)) = X.form.B (B i) (B j)) :
    Isometry.Preserves X.form Y.form e := by
  have he (j : Fin n) : (Y.form.left (e (B j))).comp e.toLinearMap = X.form.left (B j) :=
    B.ext fun i ↦ h i j
  intro v w
  have hh : (Y.form.left (e w)).comp e.toLinearMap = X.form.left w := by
    apply B.ext
    intro i
    change Y.form.B (e (B i)) (e w) = X.form.B (B i) w
    have hl : Y.form.B (e w) (e (B i)) = X.form.B w (B i) := DFunLike.congr_fun (he i) w
    rw [← Y.form.herm, ← X.form.herm w, hl]
  exact DFunLike.congr_fun hh v

namespace UnitaryFrame

theorem map (h : x.UnitaryFrame X B) {e : V ≃ₗ[ℂ] W} (he : Isometry.Preserves X.form Y.form e) :
    x.UnitaryFrame Y (B.map e) := by
  intro i j
  rw [Basis.map_apply, Basis.map_apply, he]
  exact h i j

theorem signed_map (h : x.UnitaryFrame X B) {e : V ≃ₗ[ℂ] W} (he : Isometry.Preserves X.form Y.form e) :
    (h.map he).signed = h.signed := by
  refine Marked.ext rfl (funext fun i ↦ Bool.eq_iff_iff.mpr ?_)
  rw [(h.map he).signed_plus, h.signed_plus, Basis.map_apply, Hermitian.val, he]
  rfl

theorem ratio {v : V} {w : W} (hv : X.form.B v v ≠ 0) (hw : Y.form.B w w ≠ 0)
    (hp : 0 < X.form.val v ↔ 0 < Y.form.val w) :
    0 < (X.form.B v v / Y.form.B w w).re := by
  have ha : (X.product Y).form.B (v, 0) (v, 0) ≠ 0 := by simpa [UnitaryData.product] using hv
  have hb : (X.product Y).form.B (0, w) (0, w) ≠ 0 := by simpa [UnitaryData.product] using hw
  have hc : 0 < (X.product Y).form.val (v, 0) ↔ 0 < (X.product Y).form.val (0, w) := by
    simpa [Hermitian.val, UnitaryData.product] using hp
  simpa [UnitaryData.product] using Frame.ratio_pos _ ha hb hc

theorem isometric (hb : x.UnitaryFrame X B) (hc : x.UnitaryFrame Y C)
    (hs : hb.signed = hc.signed) : ∃ e, Isometry.Preserves X.form Y.form e := by
  let r (i : Fin n) := X.form.B (B i) (B (x.partner i)) / Y.form.B (C i) (C (x.partner i))
  have hr (i : Fin n) : conj (r i) = r (x.partner i) := by
    unfold r
    rw [map_div₀, X.form.herm, Y.form.herm, x.twice]
  have hp (i : Fin n) (hi : x.partner i = i) : 0 < (r i).re := by
    have hv := hb.pair_ne i
    have hw := hc.pair_ne i
    unfold r
    rw [hi] at hv hw ⊢
    apply ratio hv hw
    rw [← hb.signed_plus, ← hc.signed_plus, hs]
  obtain ⟨t, ht⟩ := Frame.unitary_scale x r
    (fun i ↦ div_ne_zero (hb.pair_ne i) (hc.pair_ne i)) hr hp
  let e := B.equiv (C.unitsSMul t) (Equiv.refl _)
  have he (i : Fin n) : e (B i) = (t i : ℂ) • C i := by
    unfold e
    rw [Basis.equiv_apply, Equiv.refl_apply, Basis.unitsSMul_apply]
    rfl
  refine ⟨e, preserves_of_basis B ?_⟩
  intro i j
  rw [he, he, Y.form.smul, Y.form.smul_right, ← mul_assoc]
  by_cases hij : j = x.partner i
  · subst j
    exact (eq_div_iff (hc.pair_ne i)).mp (ht i)
  · rw [hb.pair_zero hij, hc.pair_zero hij, mul_zero]

end UnitaryFrame

end BMSZ.Counting.Symmetric.Marked
