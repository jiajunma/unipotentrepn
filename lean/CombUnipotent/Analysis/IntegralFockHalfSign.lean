import CombUnipotent.Analysis.IntegralFockHalfProduct

/-! # Removing the last possible sign by deformation to the compact subgroup -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]

theorem sign_unique {f : ℝ → ℂ} (hc : Continuous f) (h₀ : f 0 = 1)
    (hs : ∀ t, f t ^ 2 = 1) : f 1 = 1 := by
  have h (t) := mul_self_eq_one_iff.mp ((sq (f t)).symm.trans (hs t))
  rcases h 1 with he | he
  · exact he
  obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 (Complex.continuous_re.comp hc)
    (show (0:ℝ) ∈ Set.Icc (f 1).re (f 0).re by simp [he,h₀])
  rcases h t with h | h <;> simp [h] at ht

theorem compact_norm {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    (f : K →* ℂ) (hc : Continuous f) (k : K) : ‖f k‖ = 1 := by
  obtain ⟨B,hB⟩ := (isCompact_range hc.norm).bddAbove
  have he (z : K) : ‖f z‖ ≤ 1 := by
    by_contra! hh
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B hh
    apply hn.not_ge
    rw [← norm_pow,← map_pow]
    exact hB (Set.mem_range_self _)
  refine le_antisymm (he k) ?_
  have h := mul_le_mul_of_nonneg_left (he k⁻¹) (norm_nonneg (f k))
  rwa [← norm_mul,← map_mul,mul_inv_cancel,map_one,norm_one,mul_one] at h

variable [IsTopologicalGroup K] [LocallyCompactSpace G]
  (hf : (X.cover.proj.ker : Set G).Finite)
  {l : ℕ} (A : Canonical.Action G l) (Q : G → ℂ)
  (hk : ∀ k ∈ Kernel.compact X.defining.data.rep, (A.lift k).UnitaryFrame)
  (hm : ∀ g k, k ∈ Kernel.compact X.defining.data.rep → Q (g*k) = Q g * Q k)
  (ht : ∀ {γ : ℝ → G}, SectionTen.Moment.Fock.Schrodinger.Axis X.defining.data.rep γ →
    ∀ g u, (A.phase g (γ u) : ℂ)^2 * Q (g * γ u) = Q g)
  (χ : Kernel.compact X.defining.data.rep →* ℂ) (hc : Continuous χ)
  (hs : ∀ k : Kernel.compact X.defining.data.rep, χ k ^ 2 * Q k = 1)

include hf hk hm ht hc hs in
theorem split_of_square :
    ∃ u : A.Split, ∀ k : Kernel.compact X.defining.data.rep, (u.z k : ℂ) = χ k := by
  classical
  let K' := Kernel.compact X.defining.data.rep
  have : CompactSpace K' := X.compact
  let f : G → ℂ := fun g ↦ if h : g ∈ K' then χ ⟨g,h⟩ else 0
  have he (k : K') : f k.val = χ k := dite_eq_left k.property
  have h₁ (k) (hk' : k ∈ K') (p) (hp : p ∈ K') : f (k*p) = f k * f p :=
    (he (⟨k,hk'⟩*⟨p,hp⟩)).trans ((map_mul χ _ _).trans
      (congrArg₂ (· * ·) (he ⟨k,hk'⟩).symm (he ⟨p,hp⟩).symm))
  obtain ⟨z,hz,hp⟩ := X.polar_character hf f h₁ (hc.congr (fun k ↦ (he k).symm))
  have hn (g) : ‖z g‖ = 1 := by
    obtain ⟨k,γ,⟨U⟩,rfl⟩ := X.polar_axis hf g
    rw [hp _ _ U,he,compact_norm _ hc]
  have hne (g) : z g ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hq (g) : z g ^ 2 * Q g = 1 := by
    obtain ⟨k,γ,⟨U⟩,rfl⟩ := X.polar_axis hf g
    have e := ht U k.val 1
    rw [A.trivial_left (hk _ k.property),Circle.coe_one,one_pow,one_mul] at e
    rw [hp _ _ U,he,e,hs]
  have hcomp (k : K') : z k.val = χ k := by
    obtain ⟨_,γ,⟨U⟩,_⟩ := X.polar_axis hf 1
    simpa only [U.zero,mul_one,he] using hp k _ U 0
  have hleft (k : K') (g) : z (k.val * g) = χ k * z g := by
    obtain ⟨b,γ,⟨U⟩,rfl⟩ := X.polar_axis hf g
    rw [← mul_assoc,← Subgroup.coe_mul,hp _ _ U,hp _ _ U,he,he,map_mul]
  have hmul (g h : G) : z (g*h) = z g * z h * (A.phase g h : ℂ) := by
    let d (b : G) := z b * z h * (A.phase b h : ℂ) / z (b*h)
    have hc' : Continuous d := by
      have ha : Continuous (fun b ↦ (A.phase b h : ℂ)) := continuous_subtypeVal.comp
        (A.phase_cont.comp (continuous_id.prodMk continuous_const))
      exact ((hz.mul continuous_const).mul ha).div (hz.comp (continuous_id.mul continuous_const))
        (fun _ ↦ hne _)
    obtain ⟨p,hp',hg,hk'⟩ := X.to_compact hf g
    have h₀ : d (p 0) = 1 := by
      unfold d
      rw [A.trivial_left (hk _ hk'),Circle.coe_one,mul_one]
      apply (div_eq_one_iff_eq (hne _)).mpr
      exact (congrArg (· * z h) (hcomp ⟨_,hk'⟩)).trans (hleft ⟨_,hk'⟩ h).symm
    have hh (b) : d b ^ 2 = 1 := by
      unfold d
      rw [div_pow]
      apply (div_eq_one_iff_eq (pow_ne_zero _ (hne _))).mpr
      refine mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (hq (b*h))) ?_
      rw [mul_pow,mul_pow,hq,mul_assoc,X.square_multiplier hf A Q hk hm ht]
      rw [mul_mul_mul_comm,hq,hq,mul_one]
    have h := sign_unique (hc'.comp hp') h₀ (fun t ↦ hh (p t))
    rw [Function.comp_apply,hg] at h
    exact ((div_eq_one_iff_eq (hne _)).mp h).symm
  let u (g) : Circle := ⟨z g,by change _ ∈ Metric.sphere (0:ℂ) 1; simpa using hn g⟩
  refine ⟨⟨u,continuous_induced_rng.mpr hz,fun g h ↦ Circle.ext ?_⟩,hcomp⟩
  rw [Circle.coe_mul,Circle.coe_mul]
  exact hmul g h

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
