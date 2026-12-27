import CombUnipotent.Analysis.SymplecticNormalization

/-! # A real vacuum coefficient has strictly positive square along a Cartan axis -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology


open Module Weights
open scoped InnerProductSpace
namespace Axis

variable {l : ℕ} (T K : Implementer l) (w : Coord l)

/-- The same rotation occurs on the two sides of a positive symplectic matrix. -/
theorem conjugated (hs : ∀ p, K.sym (T.sym p) = diagonal w (K.sym p)) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u, K.op (T.op u) = ζ • scale w (K.op u) := by
  let U := (K.op.toContinuousLinearMap.comp T.op.toContinuousLinearMap).comp
    K.op.symm.toContinuousLinearMap
  have hi (u v : Model l) : pairing (U u) (U v) = pairing u v := by
    change pairing (K.op (T.op (K.op.symm u))) (K.op (T.op (K.op.symm v))) = _
    rw [K.iso,T.iso,← K.iso (K.op.symm u) (K.op.symm v)]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hc (a : Point l) (u : Model l) : U (Heisenberg.rho a u) = Heisenberg.rho (diagonal w a) (U u) := by
    obtain ⟨p,rfl⟩ := K.sym.surjective a
    obtain ⟨v,rfl⟩ := K.op.surjective u
    rw [← K.cov]
    simp only [U,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [T.cov,K.cov,hs]
  obtain ⟨ζ,hζ,h⟩ := diagonal_unique w U hi hc
  refine ⟨ζ,hζ,fun u ↦ ?_⟩
  simpa only [U,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h (K.op u)

theorem real_square (hs : ∀ p, K.sym (T.sym p) = diagonal w (K.sym p))
    (hk : K.op (Vacuum.vector l) = Vacuum.vector l)
    (hr : star (pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)) =
      pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)) :
    ∃ t : ℝ, 0 < t ∧ pairing (T.op (T.op (Vacuum.vector l))) (Vacuum.vector l) = t := by
  obtain ⟨z,hz,h⟩ := conjugated T K w hs
  have hp (u : Model l) : pairing u (Vacuum.vector l) = pairing (K.op u) (Vacuum.vector l) :=
    by simpa only [hk] using (K.iso u (Vacuum.vector l)).symm
  have hn : ∀ v : Coord l, 0 < ∏ i, RankOne.overlap (v i) :=
    fun _ ↦ Finset.prod_pos fun _ _ ↦ Vacuum.overlap_pos _
  have he := hp (T.op (Vacuum.vector l))
  rw [h,hk,vacuum_coefficient] at he
  rw [he,star_mul,← starRingEnd_apply (x := ((_ : ℝ) : ℂ)),Complex.conj_ofReal,mul_comm _ (star z)] at hr
  have hreal : star z = z := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hn w).ne') hr
  have hsq : z * z = 1 := by
    have hv : star z * z = 1 := by rw [RCLike.star_def,Complex.conj_mul',hz]; norm_num
    rwa [hreal] at hv
  refine ⟨_,hn (w+w),?_⟩
  rw [hp,h,h,hk,map_smul,smul_smul,← scale_add,hsq,vacuum_coefficient,one_mul]

theorem of_polar {A : Module.End ℝ (Phase l)} (ha : Polar (turn l) A)
    (ht : ∀ x z, T.sym (point x z) = point (A x) z)
    (hr : star (pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)) =
      pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)) :
    ∃ t : ℝ, 0 < t ∧ pairing (T.op (T.op (Vacuum.vector l))) (Vacuum.vector l) = t := by
  have he : 2 * l = finrank ℝ (Phase l) := by simp [Phase,finrank_euclideanSpace,mul_comm]
  obtain ⟨w,U,_,hc,hu⟩ := ha.diagonal he
  obtain ⟨k,rfl⟩ := CompactFrame.onto U hc
  apply real_square T ((CompactFrame.oscillator l).atPoint k) w _ (CompactFrame.action_fixed k) hr
  intro p
  obtain ⟨x,z,rfl⟩ := point_surj p
  rw [ht,CompactFrame.oscillator_point,CompactFrame.oscillator_point]
  exact point_scale (hu x) z

end Axis

end BMSZ.Analysis.Symplectic
