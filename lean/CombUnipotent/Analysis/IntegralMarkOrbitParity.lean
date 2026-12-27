import CombUnipotent.Analysis.IntegralMarkOrbitPairing

/-! # Alternating and paired primitive factors force all signed row conditions -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

theorem paired (hx : x ∈ C.p) (hd : C.d * (-1)^n = -1) :
    finrank ℂ (C.kernelEndPiece x n 1) = finrank ℂ (C.kernelEndPiece x n (-1)) := by
  obtain ⟨U,hU⟩ := graded_head hx n
  exact le_antisymm
    (grade_le hx hU (by simp) (by simp) (by rw [hd,mul_one]))
    (grade_le hx hU (by simp) (by simp) (by rw [hd,neg_mul_neg,one_mul]))

theorem even_dim (hx : x ∈ C.p) (hd : C.d * (-1)^n = 1) (he : C.ε * (-1)^n = -1)
    (ha : a*a = 1) : finrank ℂ (C.kernelEndPiece x n a) % 2 = 0 := by
  obtain ⟨U,hU⟩ := graded_head hx n
  let A := U ⊓ C.S.eigenspace (topGrade n a)
  let B : LinearMap.BilinForm ℂ A := BilinForm.restrict (C.B.compl₂ (x^n)) A
  have hs (v w : A) : B v w = -B w v := by
    change C.B v.val ((x^n) w.val) = - C.B w.val ((x^n) v.val)
    rw [C.B_swap _ v.val,skew_pow hx.1,← mul_assoc,he,neg_one_mul]
  have hn : B.Nondegenerate := by
    have hR (z : A) (h : ∀ v : A, B v z = 0) : z = 0 := by
      apply grade_nondegenerate hx hU ha (b := a) _ z h
      have hh : C.d = (-1)^n := by
        calc
          C.d = C.d * ((-1:ℂ)^n * (-1)^n) := by rw [neg_one_square,mul_one]
          _ = _ := by rw [← mul_assoc,hd,one_mul]
      rw [hh,topGrade]
    exact ⟨fun z h ↦ hR z (fun v ↦ by rw [hs,h,neg_zero]),hR⟩
  have ht : LinearMap.det ((-1:ℂ) • (LinearMap.id : Module.End ℂ A)) = 1 :=
    alternating_det hn hs (fun v w ↦ by simp)
  rw [det_smul,det_id,mul_one,neg_one_pow_eq_ite] at ht
  rw [← (hU.equiv hx ha).finrank_eq]
  split at ht
  · exact Nat.even_iff.mp ‹Even _›
  · norm_num at ht

theorem row_ok (hx : x ∈ C.p) {k : Kind} (h : RowType C k n) :
    RowOK k (finrank ℂ (C.kernelEndPiece x n 1), finrank ℂ (C.kernelEndPiece x n (-1))) := by
  have hd := h.dot
  rw [RowOK]
  split
  · rename_i ho
    intro hq
    rw [ite_eq_left ho] at hd
    have he : C.ε * (-1)^n = -1 := by
      have hz := h.square
      rw [ite_eq_left hq] at hz
      calc
        C.ε * (-1)^n = C.ε * (C.d*C.d) * (-1)^n := by rw [C.d_sq,mul_one]
        _ = _ := by rw [← mul_assoc,mul_assoc _ C.d,hd,mul_one,hz]
    exact ⟨even_dim hx hd he (by simp),even_dim hx hd he (by simp)⟩
  · rename_i ho
    rw [ite_eq_right ho] at hd
    exact paired hx hd

end BMSZ.ClassicalSpace.PolarOrbit.Graded
