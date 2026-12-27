import CombUnipotent.Analysis.PositiveRealFull

/-!
# Rallis nonvanishing on the original bilinear quotient

A single nonzero mixed coefficient suffices. This argument is independent
of the Hermitian identification and of the weak-containment criteria.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Topology

variable {H G : Type*} [Group H] [Group G] [MeasurableSpace G]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {dg : Measure G} {C : ℝ}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  (I : MatrixIntegral dg A B p q C)

omit [Group G] in
theorem closed_zero_bilinear :
    IsClosed ({0} : Set (CompletedTensor E F ⧸ I.form.ker)) := by
  apply I.form.ker.isQuotientMap_mkQ.isCoinducing.isClosed_preimage.mp
  rw [show I.form.ker.mkQ ⁻¹' ({0} : Set (CompletedTensor E F ⧸ I.form.ker)) =
    (I.form.ker : Set (CompletedTensor E F)) from Set.ext fun _ ↦
      Submodule.Quotient.mk_eq_zero _]
  exact Pairing.closed_kernel I.continuous_form

namespace Target

variable [MeasurableMul G] [dg.IsMulRightInvariant] [IsTopologicalAddGroup F]
  (T : Target H B) (ρ : G → E →L[ℂ] E) (σ : G → F →L[ℂ] F)
  (hcomm : ∀ h g y, T.act h (σ g y) = σ g (T.act h y))

/-- A nonzero mixed entry forces equality of the two relation subspaces
and a canonical equivariant topological isomorphism on the quotients. -/
theorem equiv_of_nonzero (hρ : ∀ g k x u, A g (ρ k x) u = A (g * k) x u)
    (hσ : ∀ g k y v, B g (σ k y) v = B (g * k) y v)
    (hirr : Irreducible (fun h ↦ (T.onFull ρ σ hcomm h).toLinearMap))
    {x y} (hn : I.form x y ≠ 0) :
    rel ρ σ = I.form.ker ∧
    ∃ e : (CompletedTensor E F ⧸ rel ρ σ) ≃L[ℂ] (CompletedTensor E F ⧸ I.form.ker),
      (∀ z, e ((rel ρ σ).mkQ z) = I.form.ker.mkQ z) ∧
      ∀ h z, e (T.onFull ρ σ hcomm h z) = T.onQuotient I h (e z) := by
  obtain ⟨f,hf,_,he,hi⟩ := T.projection ρ σ hcomm I hρ hσ
  have hc : IsClosed (f.ker : Set (CompletedTensor E F ⧸ rel ρ σ)) :=
    (closed_zero_bilinear I).preimage f.continuous
  have hs (h : H) (z) (hz : z ∈ f.ker) : T.onFull ρ σ hcomm h z ∈ f.ker := by
    change f (T.onFull ρ σ hcomm h z) = 0
    rw [hi,show f z = 0 from hz,map_zero]
  have hker : f.ker = ⊥ := by
    rcases hirr f.ker hc hs with hb | ht
    · exact hb
    have hz : (rel ρ σ).mkQ x ∈ f.ker := by rw [ht]; trivial
    have hmem : x ∈ I.form.ker := (Submodule.Quotient.mk_eq_zero _).mp
      ((he x).symm.trans (show f ((rel ρ σ).mkQ x) = 0 from hz))
    exact (hn (by rw [LinearMap.mem_ker.mp hmem,LinearMap.zero_apply])).elim
  have hj := LinearMap.ker_eq_bot.mp hker
  constructor
  · ext z
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.Quotient.mk_eq_zero]
    change (rel ρ σ).mkQ z = 0 ↔ I.form.ker.mkQ z = 0
    rw [← he]
    exact ⟨fun hz ↦ by rw [hz,map_zero],fun hz ↦ hj (hz.trans (map_zero f).symm)⟩
  · let e := LinearEquiv.ofBijective f.toLinearMap ⟨hj,hf.surjective⟩
    have hcont : Continuous e.symm := by
      rw [hf.continuous_iff]
      change Continuous (e.symm ∘ e)
      simp only [Function.comp_def,e.symm_apply_apply]
      exact continuous_id
    exact ⟨⟨e,f.continuous,hcont⟩,he,hi⟩

end Target

namespace Rallis

variable {s : Kind} {n k d l : ℕ}

omit [Group G] in
/-- Only the bump vector and the trivial coefficient are required. Its
integrability follows from the existing pure matrix-integral formula. -/
theorem matrix_nonzero (hg : dg ≠ 0) (a : G → Coord l →L[ℝ] Coord l)
    {x : E} {y : F} {u : U} {v : V}
    (hx : ∀ g, A g x u = 1) (hy : ∀ g, B g y v = (diagonal a (test l) g : ℂ)) :
    I.form (pureTensor x y) (pureTensor u v) ≠ 0 := by
  have h := I.integrable x y u v
  simp only [hx,one_mul,hy] at h
  have hf : Integrable (diagonal a (test l)) dg := by
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using h.re
  rw [I.formula]
  simp only [hx,one_mul,hy,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (integral_positive hg hf (test_positive a)).ne'

variable [MeasurableMul G] [dg.IsMulRightInvariant] [IsTopologicalAddGroup F]

/-- Lemma 7.10 using (6.7) and the Hausdorff coinvariant projection. -/
theorem matrix_7_10 (hm : Member s k d) {Ξ : Coord n → ℝ}
    (hΞ : HC ((source s).mult / 2) (source s).beta ((source s).nu d) Ξ)
    (hg : dg ≠ 0) (a : G → Coord l →L[ℝ] Coord l)
    (T : Target H B) (ρ : G → E →L[ℂ] E) (σ : G → F →L[ℂ] F)
    (hcomm : ∀ h g y, T.act h (σ g y) = σ g (T.act h y))
    (hρ : ∀ g t x u, A g (ρ t x) u = A (g * t) x u)
    (hσ : ∀ g t y v, B g (σ t y) v = B (g * t) y v)
    (hirr : Irreducible (fun h ↦ (T.onFull ρ σ hcomm h).toLinearMap))
    {x : E} {y : F} {u : U} {v : V}
    (hx : ∀ g, A g x u = 1) (hy : ∀ g, B g y v = (diagonal a (test l) g : ℂ)) :
    (∃ μ : ℝ, (source s).nu d + (source s).extra - s.doubled k < μ ∧
      IsBounded (source s).mult μ Ξ (fun _ ↦ 1)) ∧
    Target.rel ρ σ = I.form.ker ∧
    ∃ e : (CompletedTensor E F ⧸ Target.rel ρ σ) ≃L[ℂ] (CompletedTensor E F ⧸ I.form.ker),
      (∀ z, e ((Target.rel ρ σ).mkQ z) = I.form.ker.mkQ z) ∧
      ∀ h z, e (T.onFull ρ σ hcomm h z) = T.onQuotient I h (e z) :=
  ⟨⟨_,margin hm,trivial_bounded (Data.mult_pos _).le (Kind.beta_pos _).le hΞ⟩,
    T.equiv_of_nonzero I ρ σ hcomm hρ hσ hirr (matrix_nonzero I hg a hx hy)⟩

end Rallis
end BMSZ.Analysis.Positive
