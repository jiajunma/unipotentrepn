import CombUnipotent.Analysis.HeisenbergAverages

/-!
# Joint continuity and moderate growth in the Schwartz topology

The estimate is uniform in the test vector. Both translations and
modulations act on the Schwartz space itself.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Kernel Heisenberg.Fourier OpenCell.Kernel
open scoped SchwartzMap NNReal

/-- Global real coordinates on the Heisenberg group, including its center. -/
abbrev Parameters (l : ℕ) := Coord l × Coord l × ℝ

variable {l : ℕ}

def coordinates (l : ℕ) : Parameters l ≃ Point l where
  toFun a := ⟨a.1,a.2.1,a.2.2⟩
  invFun a := (a.q,a.p,a.z)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform moderate growth in exponential coordinates. -/
def Moderate {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (T : Point l → F →L[ℂ] F) : Prop :=
  ∀ p : Seminorm ℂ F, Continuous p → ∃ (k : ℕ) (q : Seminorm ℂ F), Continuous q ∧
    ∀ a : Parameters l, ∀ f, p (T (coordinates l a) f) ≤ wt a ^ k * q f

def packetParameters (l : ℕ) : Parameters l →L[ℝ] (E l × E l) :=
  let X : Parameters l →L[ℝ] Coord l := .fst ℝ _ _
  let Y : Parameters l →L[ℝ] Coord l := (ContinuousLinearMap.fst ℝ _ _).comp
    (.snd ℝ _ _)
  let U := (forget l).symm.toContinuousLinearMap
  ((-√2) • (U.comp X)).prod ((√2 / (2*π)) • (U.comp Y))

theorem packet_displacement (a : Parameters l) :
    displacement (packetParameters l a) = Point.mk a.1 a.2.1 (-dot a.2.1 a.1) := by
  change Point.mk (-((√2)⁻¹ • forget l ((-√2) • (forget l).symm a.1)))
    ((2*π/√2) • forget l ((√2/(2*π)) • (forget l).symm a.2.1)) _ = _
  have hs : √2 ≠ (0:ℝ) := (sqrt_pos.mpr (by norm_num)).ne'
  have hp : 2 * π ≠ 0 := by positivity
  have hx : -((√2)⁻¹ • forget l ((-√2) • (forget l).symm a.1)) = a.1 := by
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,smul_smul,mul_neg,inv_mul_cancel₀ hs,
      neg_one_smul,neg_neg]
  have hy : (2*π/√2) • forget l ((√2/(2*π)) • (forget l).symm a.2.1) = a.2.1 := by
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,smul_smul,div_mul_div_cancel₀ hs,
      div_self hp,one_smul]
  exact congrArg₂ (fun x y ↦ Point.mk x y (-dot y x)) hx hy

theorem rho_packet (a : Parameters l) (u : Model l) :
    rho (coordinates l a) u = chi (a.2.2 + dot a.2.1 a.1) •
      (lift l).symm (packet (lift l u) (packetParameters l a)) := by
  rw [← displacement_apply,ContinuousLinearEquiv.symm_apply_apply,packet_displacement]
  ext x
  rw [rho_apply,smul_apply,rho_apply,smul_eq_mul,← mul_assoc,← chi_add]
  congr 2
  simp only [phase,coordinates,Equiv.coe_fn_mk]
  ring

theorem rho_joint :
    Continuous fun z : Parameters l × Model l ↦ rho (coordinates l z.1) z.2 := by
  simp_rw [rho_packet]
  have hc := (packetParameters l).continuous.comp (continuous_fst (Y := Model l))
  have hs := continuous_shift_joint.comp
    (hc.fst.prodMk ((lift l).continuous.comp continuous_snd))
  have hm := modulate_continuous.comp (hc.snd.prodMk hs)
  have he : Continuous fun z : Parameters l × Model l ↦ chi (z.1.2.2 + dot z.1.2.1 z.1.1) := by
    unfold chi dot
    fun_prop
  exact he.smul ((lift l).symm.continuous.comp hm)

theorem rho_moderate : Moderate (rho (l := l)) := by
  intro p hp
  obtain ⟨k,r,hr,hk⟩ := modulate_bound (p.comp (lift l).symm.toLinearEquiv.toLinearMap)
    (hp.comp (lift l).symm.continuous)
  obtain ⟨m,s,hs,hm⟩ := shift_bound r hr
  let R : ℝ≥0 := ⟨1+‖packetParameters l‖,by positivity⟩
  let t := s.comp (lift l).toLinearEquiv.toLinearMap
  have ht : Continuous t := hs.comp (lift l).continuous
  refine ⟨k+m,R^(k+m) • t,continuous_const.smul ht,fun a u ↦ ?_⟩
  let z := packetParameters l a
  have hw : wt z ≤ (R : ℝ) * wt a := by
    change 1+‖packetParameters l a‖ ≤ (1+‖packetParameters l‖) * (1+‖a‖)
    nlinarith [(packetParameters l).le_opNorm a,norm_nonneg (packetParameters l),norm_nonneg a]
  have h₁ := (show wt z.1 ≤ wt z from add_le_add_right (norm_fst_le z) _).trans hw
  have h₂ := (show wt z.2 ≤ wt z from add_le_add_right (norm_snd_le z) _).trans hw
  rw [rho_packet,map_smul_eq_mul,norm_chi,one_mul]
  refine (hk z.2 (shift z.1 (lift l u))).trans ?_
  refine (mul_le_mul_of_nonneg_left (hm z.1 _) (pow_nonneg (wt_pos _).le k)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (wt_pos _).le h₂ k)
    (pow_le_pow_left₀ (wt_pos _).le h₁ m) (pow_nonneg (wt_pos _).le _)
    (by have := wt_pos a; positivity)) (apply_nonneg _ _)).trans_eq ?_
  change _ = wt a ^ (k+m) * (↑(R^(k+m)) * s (lift l u))
  rw [← pow_add,mul_pow,NNReal.coe_pow]
  ring

end BMSZ.Analysis.Heisenberg
