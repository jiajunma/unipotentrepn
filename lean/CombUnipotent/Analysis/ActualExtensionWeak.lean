import CombUnipotent.Analysis.ActualExtensionSplit
import CombUnipotent.Analysis.Positive
import CombUnipotent.Analysis.PositiveModel

/-!
# Lemma 6.13 on all classical signatures

The only positive-rank endpoint missing from the power-integrability
argument is the split orthogonal plane acting with a zero partner.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity Real MeasureTheory

variable {a s : Signature}

/-- The source is split orthogonal of dimension two and the target is zero. -/
def SplitPlane (s a : Signature) : Prop :=
  s.dim = 0 ∧ a.kind = .D ∧ a.p = 1 ∧ a.q = 1

private theorem zero_nu (h : a.kind.nu a.dim = 0) (hr : a.rank ≠ 0) :
    a.kind = .D ∧ a.p = 1 ∧ a.q = 1 := by
  have hd := ActualMargins.dim_parity a
  have hd' := a.rank_bound
  cases e : a.kind <;> rw [e] at h hd <;> simp [Kind.nu,sub_eq_zero] at h <;>
    norm_cast at h <;> simp at hd
  all_goals try omega
  rw [Signature.dim] at h
  simp [Signature.rank,e] at hr
  exact ⟨rfl,by omega,by omega⟩

theorem endpoint_iff (hn : a.kind.nu a.dim ≤ s.dim) :
    (¬(0 < (s.dim : ℝ) ∨ a.kind.nu a.dim < s.dim)) ∧ a.rank ≠ 0 ↔ SplitPlane s a := by
  constructor
  · rintro ⟨h,hr⟩
    push Not at h
    have he : (s.dim : ℝ) = 0 := le_antisymm h.1 (Nat.cast_nonneg _)
    exact ⟨by exact_mod_cast he,zero_nu ((le_antisymm hn h.2).trans he) hr⟩
  · rintro ⟨hs,ha,hp,hq⟩
    simp [hs,ha,Signature.rank,Kind.nu,show a.dim = 2 by simp [Signature.dim,hp,hq],hp,hq]

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {J : Coord a.rank → ℝ}

/-- If the rank vanishes, adding one to the exponent changes no
coefficient bound, since the Cartan mass is identically zero. -/
theorem powers (T : Cartan dg J)
    (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hn : a.kind.nu a.dim ≤ s.dim) (he : ¬ SplitPlane s a)
    (f : G → ℂ) (hm : Measurable f) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g, ‖f g‖ ≤ A * exp (-(a.kind.mult / 2) * s.dim * mass (T.coord g)))
    (p : ℝ) (hp : 2 < p) : Integrable (fun g ↦ ‖f g‖ ^ p) dg := by
  have hc : 0 < a.kind.mult := by linarith [show 0 < a.kind.mult/2 from a.kind.alpha_pos]
  by_cases hy : 0 < (s.dim : ℝ) ∨ a.kind.nu a.dim < s.dim
  · exact almost_square T D hc a.kind.beta_pos.le hn hy p hp f hm hA h (Nat.cast_nonneg _)
  have hr : a.rank = 0 := by
    by_contra hr
    exact he ((endpoint_iff hn).mp ⟨hy,hr⟩)
  have hi : IsEmpty (Fin a.rank) := by rw [hr]; infer_instance
  apply almost_square T D hc a.kind.beta_pos.le (N := (s.dim : ℝ)+1)
    (by linarith) (Or.inl (by positivity)) p hp f hm hA _ (by positivity)
  intro g
  simpa [mass] using h g

variable [Group G] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {τ : Positive.Action G Q} {W : Prop}

/-- The extra representation-theoretic input is restricted to the
virtually abelian split plane. The compact endpoints use CHH as usual. -/
theorem weak (T : Cartan dg J)
    (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hn : a.kind.nu a.dim ≤ s.dim) (chh : Positive.CHH88 dg τ W)
    (edge : SplitPlane s a → W)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (hb : ∀ y : S, Measurable (Positive.coeff τ y y) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ g, ‖Positive.coeff τ y y g‖ ≤
        A * exp (-(a.kind.mult / 2) * s.dim * mass (T.coord g))) : W := by
  by_cases he : SplitPlane s a
  · exact edge he
  apply chh S hd
  intro y
  obtain ⟨hm,A,hA,h⟩ := hb y
  exact powers T D hn he _ hm hA h

theorem lemma_6_13 {K : Type*} [TopologicalSpace K] [CompactSpace K] {l : ℕ}
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hn : a.kind.nu a.dim ≤ s.dim) (chh : Positive.CHH88 dg τ W)
    (edge : SplitPlane s a → W)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (A : K → Model l →ₗ[ℝ] Model l) (hc : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (hm : ∀ y : S, Measurable (Positive.coeff τ y y))
    (hb : ∀ y : S, ∃ u v : Model l, ∀ g, InModel A u v a.kind.mult a.dim s.dim
      (T.coord g) (0 : Coord 0) (Positive.coeff τ y y g)) : W := by
  refine weak T D hn chh edge S hd ?_
  intro y
  obtain ⟨u,v,h⟩ := hb y
  exact ⟨hm y,Positive.normal A hc u v h⟩

end BMSZ.Analysis.ActualExtension
