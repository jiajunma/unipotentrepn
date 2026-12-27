import CombUnipotent.Analysis.SphericalRootsBlock

/-! # A two-step law forced by the first two homogeneities -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Block
open RootDensity Real Topology Filter

variable {R : Signature} {n : ℕ} {o : Order R n} {P : Simple R}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Axis G R}
  (D : Block o P) (E : Germ A o)

abbrev X (P : Simple R) := Shell.Space P.m P.n

def error (x : Pair P) := D.law E x - (x.1 + x.2)

theorem derivative : HasStrictFDerivAt (𝕜 := ℝ) (D.error E) 0 0 := by
  obtain ⟨L,hL⟩ := D.law_strict E
  have hi (f : X P →L[ℝ] Pair P) (h : (fun x ↦ D.law E (f x)) = id) (x : X P) : L (f x) = x := by
    have hd : HasStrictFDerivAt (D.law E) L (f 0) := by rw [map_zero]; exact hL
    have he := hd.comp (f := ⇑f) 0 f.hasStrictFDerivAt
    rw [h] at he
    exact DFunLike.congr_fun (he.hasFDerivAt.unique (hasFDerivAt_id _)) x
  have hl (x : Pair P) : L x = x.1 + x.2 := by
    let f := ContinuousLinearMap.inl ℝ (X P) (X P)
    let g := ContinuousLinearMap.inr ℝ (X P) (X P)
    have hh : L (f x.1 + g x.2) = x.1 + x.2 := by
      rw [map_add,hi f (funext (D.right E)),hi g (funext (D.left E))]
    simpa [f,g] using hh
  have he : D.error E = D.law E - L := funext fun x ↦ by rw [Pi.sub_apply,hl,error]
  rw [he]
  exact (hL.sub L.hasStrictFDerivAt).congr_fderiv (sub_self L)

def δ (s : ℝ) (x : Pair P) : Pair P := (Shell.shrink s x.1,Shell.shrink s x.2)

theorem expand (s : ℝ) (x : X P) :
    Shell.shrink s x = (exp (-s) • x.1,exp (-(2*s)) • x.2) := rfl

theorem covariance (s : ℝ) (x : Pair P) :
    D.error E (δ s x) = Shell.shrink s (D.error E x) := by
  rw [error,δ,D.law_scale,error]
  simp only [expand,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_sub,smul_add,
    Prod.mk_add_mk,Prod.mk_sub_mk]

theorem tends (x : Pair P) : Tendsto (fun s ↦ δ s x) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero
  have h' : Tendsto (fun s : ℝ ↦ exp (-(2*s))) atTop (𝓝 0) :=
    h.comp (Tendsto.const_mul_atTop two_pos tendsto_id)
  simp only [δ,expand]
  simpa only [zero_smul,Prod.mk_zero_zero] using
    ((h.smul_const x.1.1).prodMk_nhds (h'.smul_const x.1.2)).prodMk_nhds
      ((h.smul_const x.2.1).prodMk_nhds (h'.smul_const x.2.2))

theorem contraction {s b : ℝ} (hs : 0 ≤ s) (x y : X P)
    (h : b = 1 ∨ b = 2 ∧ x.1 = y.1) :
    ‖Shell.shrink s x - Shell.shrink s y‖ ≤ exp (-(b*s)) * ‖x-y‖ := by
  rw [expand,expand,Prod.mk_sub_mk,← smul_sub,← smul_sub,Prod.norm_mk,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _)]
  apply max_le
  · rcases h with rfl|⟨rfl,he⟩
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) (exp_pos _).le
    rw [he,sub_self,norm_zero,mul_zero]
    positivity
  apply mul_le_mul _ (norm_snd_le (x-y)) (norm_nonneg _) (exp_pos _).le
  apply exp_le_exp.mpr
  rcases h with rfl|⟨rfl,_⟩ <;> linarith

theorem fixed_diff (x y : Pair P) (b u : ℝ)
    (h : b = 1 ∨ b = 2 ∧ x.1.1 = y.1.1 ∧ x.2.1 = y.2.1)
    (hu : ∀ s, exp (-(b*s)) * |u| ≤ ‖D.error E (δ s x) - D.error E (δ s y)‖) :
    u = 0 := by
  have he (ε : ℝ) (hε : 0 < ε) : |u| ≤ ε * ‖x-y‖ := by
    have ht := (tends x).prodMk_nhds (tends y)
    obtain ⟨s,hs,h₀⟩ := ((eventually_ge_atTop 0).and
      (ht.eventually ((D.derivative E).isLittleO.def hε))).exists
    have h₁ : ‖D.error E (δ s x) - D.error E (δ s y)‖ ≤ ε * ‖δ s x - δ s y‖ := by
      simpa using h₀
    have h₂ : ‖δ s x - δ s y‖ ≤ exp (-(b*s)) * ‖x-y‖ := by
      rw [δ,δ,Prod.mk_sub_mk,Prod.norm_mk]
      exact max_le ((contraction hs x.1 y.1 (by tauto)).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) (exp_pos _).le))
        ((contraction hs x.2 y.2 (by tauto)).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) (exp_pos _).le))
    have hh := (hu s).trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ hε.le))
    rw [mul_left_comm] at hh
    exact le_of_mul_le_mul_left hh (exp_pos _)
  have hv : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hv.mul_const ‖x-y‖
  rw [zero_mul] at ht
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact abs_nonpos_iff.mp (ge_of_tendsto ht (hp.mono he))

theorem fst_zero (x : Pair P) : (D.error E x).1 = 0 := by
  have hz : D.error E 0 = 0 := by
    change D.law E (0,0) - (0+0) = 0
    rw [D.left,add_zero,sub_zero]
  funext i
  refine D.fixed_diff E x 0 1 _ (.inl rfl) (fun s ↦ ?_)
  rw [D.covariance,D.covariance,hz,expand,expand,Prod.mk_sub_mk,Prod.fst_zero,Prod.snd_zero,
    smul_zero,smul_zero,sub_zero,sub_zero,one_mul]
  apply le_trans _ (norm_fst_le _)
  apply le_trans _ (norm_le_pi_norm _ i)
  simp [Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem snd_same (x y : Pair P) (h : x.1.1 = y.1.1) (h' : x.2.1 = y.2.1) :
    (D.error E x).2 = (D.error E y).2 := by
  funext i
  apply sub_eq_zero.mp
  refine D.fixed_diff E x y 2 _ (.inr ⟨rfl,h,h'⟩) (fun s ↦ ?_)
  rw [D.covariance,D.covariance,expand,expand,Prod.mk_sub_mk,← smul_sub,← smul_sub]
  apply le_trans _ (norm_snd_le _)
  apply le_trans _ (norm_le_pi_norm _ i)
  simp [Real.norm_eq_abs,abs_of_pos (exp_pos _)]

def cross (x y : Coord P.m) := (D.error E ((x,0),(y,0))).2

theorem cross_cont (y : Coord P.m) : Continuous (fun x ↦ D.cross E x y) := by
  have he : Continuous (D.error E) := (D.law_cont E).sub (continuous_fst.add continuous_snd)
  exact (he.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).snd

theorem law_eq (x y : X P) : D.u E x * D.u E y =
    D.u E (x.1 + y.1,x.2+y.2+D.cross E x.1 y.1) := by
  rw [← D.law_mul]
  apply congrArg
  have he : D.law E (x,y) = x + y + D.error E (x,y) := (add_sub_cancel _ _).symm
  rw [he]
  exact Prod.ext (by rw [Prod.fst_add,D.fst_zero,add_zero]; rfl)
    (congrArg (x.2 + y.2 + ·) (D.snd_same E (x,y) ((x.1,0),(y.1,0)) rfl rfl))

end BMSZ.Analysis.Positive.ClassicalRoots.Block
