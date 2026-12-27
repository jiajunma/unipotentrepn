import CombUnipotent.Analysis.PrincipalWittTensor

/-! # The sharp reverse exponent on the restricted group -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg QuaternionicBoundary

abbrev seed := pureTensor (Vacuum.vector 8) (Vacuum.vector 8)

variable {J : Type*} [TopologicalSpace J] {W : Oscillator (Sp × Ostar) 8}
  (D : Frames (J := J) W) (hv : Vacuum.Spherical W.vacuum)
  {p q : Seminorm ℂ Tensor} {c : ℝ} (I : MatrixIntegral ds (source W) (source W) p q c)

include D hv

theorem quotient_coefficient (h : Ostar) :
    ‖Pairing.reduce I.form (I.form.ker.mkQ (moveRight W h seed))
      (I.form.flip.ker.mkQ seed)‖ = oppositeLift spCoord orthCoord h := by
  rw [Pairing.reduce_mk,seed,moveRight,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,
    I.formula]
  have he (g : Sp) : source W g (Vacuum.vector 8) (Vacuum.vector 8) *
      source W g ((swap W).move.left h (Vacuum.vector 8)) (Vacuum.vector 8) =
      (oppositeTerm spCoord orthCoord (g,h) : ℂ) := by
    rw [mul_comm]
    change (swap W).coeff (1,g) _ _ * _ = _
    rw [← (swap W).move.first]
    exact product_exact D hv g h
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.norm_real]
  exact Real.norm_of_nonneg (opposite_nonneg spCoord orthCoord h)

theorem no_native (μ η a : ℝ) (M : Coord 1 → ℝ)
    (hμ : 0 < μ + η) (ha : 0 ≤ a) (hm : IsBounded 2 μ (orth.xi (dk .orthogonal)) M)
    (h1 : ∀ h, 1 ≤ a * M (orthCoord.coord h))
    (L : ReducedBound I.form (moveRight W) orthCoord.coord 2 η (orth.xi (dk .orthogonal))) :
    False := by
  let x := I.form.ker.mkQ seed
  let y := I.form.flip.ker.mkQ seed
  have h := haar_two orthCoord (outside_density (orth.scale_pos _ _)) orthHC
    (by norm_num) hm L.growth (fun t ↦ (L.pos t).le) (M := 0) (by linarith)
    (fun h ↦ ∫ g, W.vacuum (g,h) * W.vacuum (g,1) ∂ds)
  apply (fubini_failure D hv).2.2.2
  have hs : Measurable (oppositeLift spCoord orthCoord) :=
    (opposite_measurable spCoord orthCoord (sp.inner_meas _ _) (orth.outer_meas _ _)
      ).stronglyMeasurable.integral_prod_left'.measurable
  refine h ?_ (mul_nonneg ha (mul_nonneg (apply_nonneg L.P x) (apply_nonneg L.Q y))) ?_
  · simp_rw [product_exact D hv,integral_complex_ofReal]
    exact (Complex.continuous_ofReal.measurable.comp hs).aestronglyMeasurable
  intro b
  simp_rw [product_exact D hv,integral_complex_ofReal]
  rw [Complex.norm_real]
  change ‖oppositeLift spCoord orthCoord b‖ ≤ _
  rw [Real.norm_of_nonneg (opposite_nonneg spCoord orthCoord b)]
  have hb := L.estimate b x y
  unfold x y at hb
  rw [L.act_mk,quotient_coefficient D hv I] at hb
  have ht := mul_le_mul (h1 b) hb (opposite_nonneg _ _ _) (zero_le_one.trans (h1 b))
  rw [one_mul] at ht
  refine ht.trans_eq ?_
  simp [x,y]
  ring

theorem reverse_native [CompactSpace J] :
    ∃ (p q : Seminorm ℂ Tensor) (c : ℝ) (I : MatrixIntegral ds (source W) (source W) p q c),
      0 < c ∧ IsGreatest {η : ℝ | Nonempty (ReducedBound I.form (moveRight W)
        orthCoord.coord 2 η (orth.xi (dk .orthogonal)))} 1 := by
  obtain ⟨p,q,c,I,hc,hI⟩ := reverse_bound D
  refine ⟨p,q,c,I,hc,hI,?_⟩
  intro η hη
  obtain ⟨L⟩ := hη
  by_contra! hgt
  exact no_native D hv I (-1) η 1 (fun _ ↦ 1) (by linarith) zero_le_one
    (trivial_input orthHC) (by simp) L

end BMSZ.Analysis.Principal.Model.QMat
