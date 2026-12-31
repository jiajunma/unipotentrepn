import CombUnipotent.Analysis.HeisenbergWeylCovariance
import Mathlib.Analysis.Fourier.Inversion

/-!
# A nonzero intertwiner by Fourier inversion

Conjugating the Gaussian average multiplies the kernel by every real
Fourier character of phase space. The original kernel is nonzero at the
origin as soon as the chosen scalar test detects the chosen vector.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel MeasureTheory FourierTransform Filter
open scoped SchwartzMap InnerProductSpace

variable {l : ℕ}
abbrev HilbertPlane (l : ℕ) := SumSpace (E l) (E l)

def turn (w : HilbertPlane l) : Plane l := (-w.ofLp.2,w.ofLp.1)

theorem factor_turn (w : HilbertPlane l) (x : Plane l) :
    factor x (turn w) = (Real.fourierChar (-⟪WithLp.toLp 2 x,w⟫_ℝ) : ℂ) * factor (turn w) x := by
  simp only [factor,turn,OpenCell.Kernel.phase,neg_neg,WithLp.prod_inner_apply,
    ← Circle.coe_mul,← AddChar.map_add_eq_mul,inner_neg_right,
    real_inner_comm x.1 w.ofLp.1]
  ring_nf

theorem zero_of_integrals {f : Plane l → ℂ} (hc : Continuous f) (hi : Integrable f)
    (he : ∀ w : HilbertPlane l,
      (∫ x, (Real.fourierChar (-⟪WithLp.toLp 2 x,w⟫_ℝ) : ℂ) * f x) = 0) : f 0 = 0 := by
  let g : HilbertPlane l → ℂ := fun x ↦ f x.ofLp
  have hg : Continuous g := hc.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
  have hμ := WithLp.volume_preserving_ofLp (E l) (E l)
  have heme := (MeasurableEquiv.toLp 2 (Plane l)).symm.measurableEmbedding
  have h' : Integrable g := (hμ.integrable_comp_emb heme).mpr hi
  have hz : 𝓕 g = 0 := by
    funext w
    rw [Real.fourier_eq]
    refine (hμ.integral_comp heme (fun x ↦
      (Real.fourierChar (-⟪WithLp.toLp 2 x,w⟫_ℝ) : ℂ) * f x)).trans (he w)
  have h0 := hg.fourierInv_fourier_eq h' (by rw [hz];exact integrable_zero _ _ _)
  rw [hz] at h0
  change g 0 = 0
  rw [← h0,Real.fourierInv_eq]
  simp

theorem gaussian_origin (l : ℕ) : amplitude (gaussian l) (gaussian l) 0 = 1 := by
  rw [amplitude,← SchwartzMap.fourier_coe,Real.fourier_eq]
  simpa [window_apply] using gaussian_unit l

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  {P : Point l →* (F ≃L[ℂ] F)} (h : InCategory P)

include h in
theorem commute (w : HilbertPlane l) (x : Plane l) (u : F) :
    P (displacement x) (P (displacement (turn w)) u) =
      (Real.fourierChar (-⟪WithLp.toLp 2 x,w⟫_ℝ) : ℂ) •
        P (displacement (turn w)) (P (displacement x) u) := by
  rw [mul h,mul h,factor_turn,add_comm x,mul_smul]

variable [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F]

theorem nonzero : ∃ u : F, operator h (gaussian l) (gaussian l) u ≠ 0 := by
  by_contra! h0
  obtain ⟨u,hu⟩ := h.nonzero
  refine hu (dual_ext fun L ↦ ?_)
  rw [map_zero]
  let g := gaussian l
  let f (x : Plane l) := amplitude g g x * L (P (displacement x) u)
  have he (w : HilbertPlane l) :
      (∫ x, (Real.fourierChar (-⟪WithLp.toLp 2 x,w⟫_ℝ) : ℂ) * f x) = 0 := by
    let T := P (displacement (turn w))
    let M := L.comp T.symm.toContinuousLinearMap
    have h' := (applied h g g (T u) M).2
    rw [show average h g g (T u) = 0 from h0 _,map_zero] at h'
    refine Eq.trans ?_ h'.symm
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show P (displacement x) (T u) = _ from commute h w x u,map_smul]
    have hM (v : F) : M (P (displacement (turn w)) v) = L v :=
      congrArg L (T.symm_apply_apply _)
    rw [hM,smul_eq_mul]
    dsimp only [f]
    ring
  have hc := (amplitude_cont g g).mul (L.continuous.comp (orbit_cont h u))
  have hz := zero_of_integrals (f := f) hc (applied h g g u L).1 he
  have hd : displacement (0 : Plane l) = 1 := by simp [displacement];rfl
  dsimp only [f,g] at hz
  rw [gaussian_origin,one_mul,hd,map_one] at hz
  exact hz

include h in
/-- Every irreducible model receives an injective equivariant continuous
linear map from Schwartz space with dense image. This statement makes
no closed-range assumption. -/
theorem dense_intertwiner :
    ∃ T : Model l →L[ℂ] F, Function.Injective T ∧ DenseRange T ∧
      ∀ a v, T (rho a v) = P a (T v) := by
  obtain ⟨u,hu⟩ := nonzero h
  let T := intertwiner h (gaussian l) u
  have he : ∀ a v, T (rho a v) = P a (T v) := intertwines h _ _
  have hn : T (Vacuum.vector l) ≠ 0 := hu
  refine ⟨T,?_,?_,he⟩
  · have hi (a : Point l) (v : Model l) (hv : T v = 0) : T (rho a v) = 0 := by
      rw [he,hv,map_zero]
    rcases Heisenberg.irreducible (LinearMap.ker T.toLinearMap) T.isClosed_ker hi with hK|hK
    · exact LinearMap.ker_eq_bot.mp hK
    · exact (hn (show Vacuum.vector l ∈ LinearMap.ker T.toLinearMap from hK.symm ▸
        Submodule.mem_top)).elim
  · let U := LinearMap.range T.toLinearMap
    have hi (a : Point l) : Set.MapsTo (P a) (U : Set F) U := by
      rintro _ ⟨v,rfl⟩
      exact ⟨rho a v,he a v⟩
    have hi' (a : Point l) (x : F) (hx : x ∈ U.topologicalClosure) :
        P a x ∈ U.topologicalClosure :=
      (hi a).closure (P a).continuous hx
    have ht : U.topologicalClosure = ⊤ := by
      refine (h.irreducible _ U.isClosed_topologicalClosure hi').resolve_left fun e ↦ ?_
      have hy := U.le_topologicalClosure (show T (Vacuum.vector l) ∈ U from ⟨_,rfl⟩)
      rw [e] at hy
      exact hn hy
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr ht

end BMSZ.Analysis.Heisenberg.Weyl
