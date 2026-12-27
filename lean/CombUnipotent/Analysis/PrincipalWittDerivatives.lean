import CombUnipotent.Analysis.PrincipalWittVolume

/-! # Local uniform rapid decay for linear changes of variables -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat.Pullback
open Filter Topology

variable {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : T → E ≃L[ℝ] E) (u : SchwartzMap E ℂ)

def family (t : T) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (L t) u

theorem deriv_formula (t : T) (x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (family L u t) x =
      (iteratedFDeriv ℝ n u (L t x)).compContinuousLinearMap fun _ ↦ (L t).toContinuousLinearMap :=
  (L t).toContinuousLinearMap.iteratedFDeriv_comp_right (u.smooth n) x le_rfl

theorem rapid_bound (t : T) (k n : ℕ) (x : E) :
    ‖x‖^k * ‖iteratedFDeriv ℝ n (family L u t) x‖ ≤
      ‖(L t).symm.toContinuousLinearMap‖^k * ‖(L t).toContinuousLinearMap‖^n *
        SchwartzMap.seminorm ℝ k n u := by
  have hx : ‖x‖ ≤ ‖(L t).symm.toContinuousLinearMap‖ * ‖L t x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      (L t).symm.toContinuousLinearMap.le_opNorm (L t x)
  have hd := (iteratedFDeriv ℝ n u (L t x)).norm_compContinuousLinearMap_le
    (fun _ ↦ (L t).toContinuousLinearMap)
  rw [deriv_formula]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) hd (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n u (L t x))
    (by positivity))
  exact le_of_eq (by ring)

variable [TopologicalSpace T]

theorem deriv_continuous (h : Continuous (fun t ↦ (L t).toContinuousLinearMap)) (n : ℕ) :
    Continuous (fun p : T × E ↦ iteratedFDeriv ℝ n (family L u p.1) p.2) := by
  simp only [deriv_formula]
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n ↦ E) (fun _ : Fin n ↦ E) ℂ
  have h' : Continuous (fun p : T × E ↦ L p.1 p.2) :=
    (h.comp continuous_fst).clm_apply continuous_snd
  have hm : Continuous (fun p : T × E ↦ C (fun _ ↦ (L p.1).toContinuousLinearMap)) :=
    C.coe_continuous.comp (continuous_pi fun _ ↦ h.comp continuous_fst)
  exact hm.clm_apply ((u.smooth n).continuous_iteratedFDeriv'.comp h')

theorem local_bound (h : Continuous (fun t ↦ (L t).toContinuousLinearMap))
    (h' : Continuous (fun t ↦ (L t).symm.toContinuousLinearMap)) (t : T) (k n : ℕ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ n (family L u s) x‖ ≤ C := by
  let F (s : T) := ‖(L s).symm.toContinuousLinearMap‖^k * ‖(L s).toContinuousLinearMap‖^n *
    SchwartzMap.seminorm ℝ k n u
  have hc : Continuous F := ((h'.norm.pow k).mul (h.norm.pow n)).mul continuous_const
  refine ⟨F t + 1,?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (F t)))] with s hs x
  exact (rapid_bound _ _ _ _ _ _).trans (le_of_lt hs)

end BMSZ.Analysis.Principal.Model.QMat.Pullback
