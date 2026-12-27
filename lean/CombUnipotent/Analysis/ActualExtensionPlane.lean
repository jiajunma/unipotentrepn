import CombUnipotent.Analysis.ActualExtensionWeak

/-!
# Failure of the power-integrability step at the split plane

Use the Cartan integration formula on either the full chamber or a
restricted chamber containing the positive half-axis.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity MeasureTheory
open scoped ENNReal

variable {a s : Signature} {G : Type*} [MeasurableSpace G]
  {dg : Measure G} {C : ℝ} {J : Coord a.rank → ℝ}

def orthant (a : Signature) : Set (Coord a.rank) :=
  Set.univ.pi (fun _ ↦ Set.Ici (0 : ℝ))

theorem SplitPlane.rank (h : SplitPlane s a) : a.rank = 1 := by
  simp [Signature.rank,h.2.1,h.2.2.1,h.2.2.2]

theorem SplitPlane.chamber (h : SplitPlane s a) : a.chamber = Set.univ := by
  ext t
  suffices t ∈ a.chamber by simp [this]
  have := h.rank
  exact ⟨fun i j hij ↦ by omega,fun i ↦ Or.inr ⟨h.2.1,h.2.2.1.trans h.2.2.2.symm⟩⟩

theorem SplitPlane.rootProd (h : SplitPlane s a) (t : Coord a.rank) :
    a.rootProd Real.sinh t = 1 := by
  have he (i : Fin a.rank) : Finset.Ioi i = ∅ := by
    ext j
    have := h.rank
    simp only [Finset.mem_Ioi,Finset.notMem_empty,iff_false]
    omega
  simp [Signature.rootProd,he,Signature.short,Signature.long,h.2.1,h.2.2.1,h.2.2.2]

theorem SplitPlane.jacobian (h : SplitPlane s a) (t : Coord a.rank) :
    a.jacobian C t = C := by
  simp [Signature.jacobian,h.chamber,h.rootProd]

theorem SplitPlane.infinite (h : SplitPlane s a) (T : Cartan dg J) (hc : 0 < C)
    (hj : ∀ t ∈ orthant a, C ≤ J t) : dg Set.univ = ∞ := by
  have hv : volume (orthant a) = ∞ := by
    unfold orthant
    rw [volume_pi_pi]
    simp [Real.volume_Ici,h.rank]
  have he := T.formula (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
  simp only [one_mul, ENNReal.ofReal_one,lintegral_const] at he
  rw [he]
  apply top_unique
  calc
    ∞ = ∫⁻ (_ : Coord a.rank) in orthant a, ENNReal.ofReal C := by
      rw [setLIntegral_const,hv,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    _ ≤ ∫⁻ t in orthant a, ENNReal.ofReal (J t) := by
      refine setLIntegral_mono' (MeasurableSet.pi Set.countable_univ (fun _ _ ↦ measurableSet_Ici)) ?_
      exact fun t ht ↦ ENNReal.ofReal_le_ofReal (hj t ht)
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem SplitPlane.infinite_full (h : SplitPlane s a) (T : Cartan dg (a.jacobian C))
    (hc : 0 < C) : dg Set.univ = ∞ :=
  h.infinite T hc fun t _ ↦ (h.jacobian t).ge

theorem SplitPlane.infinite_restricted (h : SplitPlane s a) {S : Set (Coord a.rank)}
    (T : Cartan dg (a.restricted S C)) (hc : 0 < C)
    (hs : orthant a ⊆ S) : dg Set.univ = ∞ := by
  apply h.infinite T hc
  intro t ht
  simp only [Signature.restricted,Set.indicator_of_mem (hs ht),h.rootProd,mul_one,le_refl]

theorem constant_diverges (h : dg Set.univ = ∞) (f : G → ℂ) {A : ℝ} (ha : 0 < A)
    (hf : ∀ g, ‖f g‖ = A) (p : ℝ) : ¬ Integrable (fun g ↦ ‖f g‖ ^ p) dg := by
  simp_rw [hf]
  rw [integrable_const_iff_isFiniteMeasure (Real.rpow_pos_of_pos ha p).ne',
    isFiniteMeasure_iff,h]
  simp

variable [Group G] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {τ : Positive.Action G Q}

/-- No dense subspace supplies the required integrability for a nonzero
unitary scalar action on a group of infinite Haar volume. -/
theorem no_dense_powers [Nontrivial Q] (h : dg Set.univ = ∞)
    (hτ : ∀ g y, ‖Positive.coeff τ y y g‖ = ‖y‖ ^ 2)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q)) (p : ℝ) :
    ¬ ∀ y : S, Integrable (fun g ↦ ‖Positive.coeff τ y y g‖ ^ p) dg := by
  obtain ⟨z,hz⟩ := exists_ne (0 : Q)
  obtain ⟨y,hs,hy⟩ := hd.inter_open_nonempty _ isClosed_singleton.isOpen_compl
    (show ({(0 : Q)}ᶜ : Set Q).Nonempty from ⟨z,hz⟩)
  have hp := norm_pos_iff.mpr (show y ≠ 0 from hs)
  exact fun hi ↦ constant_diverges h _ (pow_pos hp 2) (fun g ↦ hτ g y) p (hi ⟨y,hy⟩)

omit [MeasurableSpace G] in
/-- A unitary action on the one-dimensional zero oscillator has
constant diagonal modulus, including any possible character twist. -/
theorem scalar_norm (h : Module.finrank ℂ Q = 1) (τ : Positive.Action G Q) (g : G) (y : Q) :
    ‖Positive.coeff τ y y g‖ = ‖y‖ ^ 2 := by
  obtain ⟨z,hz,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (τ g).toLinearMap
  have he : τ g y = z • y := DFunLike.congr_fun hz y
  have hu := (τ g).norm_map y
  rw [he,norm_smul] at hu
  rw [Positive.coeff,he,inner_smul_right,norm_mul,← inner_self_re_eq_norm,
    inner_self_eq_norm_mul_norm,← mul_assoc,hu,sq]

theorem SplitPlane.no_dense (h : SplitPlane s a) (T : Cartan dg J) (hc : 0 < C)
    (hj : ∀ t ∈ orthant a, C ≤ J t) (τ : Positive.Action G Q)
    (hQ : Module.finrank ℂ Q = 1)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q)) (p : ℝ) :
    ¬ ∀ y : S, Integrable (fun g ↦ ‖Positive.coeff τ y y g‖ ^ p) dg := by
  have : Nontrivial Q := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ Q by omega)
  exact no_dense_powers (h.infinite T hc hj) (scalar_norm hQ τ) S hd p

end BMSZ.Analysis.ActualExtension
