import CombUnipotent.Analysis.OpenCellGeometryDense

/-! # A Sobolev criterion for closed image without factorization -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Topology Filter

variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}

omit [Group H] [IsUniformAddGroup A] [IsUniformAddGroup U] in
/-- Transfer of operators obtained by differentiating the group action.
Only pointwise convergence of difference quotients is used. -/
theorem intertwine_derivative [T2Space U]
    (h : ∀ g x, φ (σ g x) = ρ g (φ x))
    (p : ℝ → H) {L : A →L[ℂ] A} {R : U →L[ℂ] U}
    (hL : ∀ x, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (σ (p t) x - σ (p 0) x))
      (𝓝[≠] 0) (𝓝 (L x)))
    (hR : ∀ u, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (ρ (p t) u - ρ (p 0) u))
      (𝓝[≠] 0) (𝓝 (R u))) (x) : φ (L x) = R (φ x) := by
  have he := (φ.continuous.tendsto _).comp (hL x)
  simp only [Function.comp_def,map_smul,map_sub,h] at he
  exact tendsto_nhds_unique he (hR _)

/-- A sufficient extra hypothesis on the small model, for example when its
topology comes from elliptic powers with a common conjugate test map.
Only the action of the same differential operators on U is needed. -/
def Sobolev (B : Pairing D A) (φ : A →L[ℂ] U) (j : A →L⋆[ℂ] D) : Prop :=
  ∀ p : Seminorm ℂ A, Continuous p →
    ∃ (L : A →L[ℂ] A) (R : U →L[ℂ] U), (∀ x, φ (L x) = R (φ x)) ∧
      ∀ x, p x ^ 2 ≤ ‖B (j x) (L x)‖

variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ U] [PolynormableSpace ℂ D]
  {j : A →L⋆[ℂ] D}

omit [PolynormableSpace ℂ A] [IsUniformAddGroup A] [IsUniformAddGroup U] in
theorem Sobolev.bound (h : Sobolev B φ j)
    (hc : Continuous (fun z : D × U ↦ C z.1 z.2))
    (hφ : ∀ x a, C x (φ a) = B x a) (p : Seminorm ℂ A) (hp : Continuous p) :
    ∃ q : Seminorm ℂ U, Continuous q ∧ ∀ x, p x ≤ q (φ x) := by
  obtain ⟨r,s,hr,hs,hb⟩ := Frechet.pairing_seminorms hc
  let t := p + r.comp j.toLinearMap
  have ht : Continuous t := hp.add (hr.comp j.continuous)
  obtain ⟨L,R,he,hl⟩ := h t ht
  refine ⟨s.comp R.toLinearMap,hs.comp R.continuous,fun x ↦ ?_⟩
  have h₁ : r (j x) ≤ t x := le_add_of_nonneg_left (apply_nonneg p x)
  have h₂ : p x ≤ t x := le_add_of_nonneg_right (apply_nonneg r (j x))
  have h₃ := hl x
  rw [← hφ,he] at h₃
  have h₄ := h₃.trans ((hb _ _).trans
    (mul_le_mul_of_nonneg_right h₁ (apply_nonneg _ _)))
  change p x ≤ s (R (φ x))
  by_cases hz : 0 < t x
  · rw [sq] at h₄
    exact h₂.trans (le_of_mul_le_mul_left h₄ hz)
  · exact h₂.trans ((le_of_not_gt hz).trans (apply_nonneg _ _))

theorem Sobolev.uniform (h : Sobolev B φ j)
    (hc : Continuous (fun z : D × U ↦ C z.1 z.2))
    (hφ : ∀ x a, C x (φ a) = B x a) : IsUniformInducing φ := by
  have ht : Tendsto id (comap φ (𝓝 (0 : U))) (𝓝 (0 : A)) := by
    rw [(PolynormableSpace.withSeminorms ℂ A).tendsto_nhds]
    rintro ⟨p,hp⟩ ε hε
    obtain ⟨q,hq,hb⟩ := h.bound hc hφ p hp
    have hm : Tendsto (q ∘ φ) (comap φ (𝓝 (0 : U))) (𝓝 (0:ℝ)) :=
      (hq.tendsto' 0 0 (map_zero q)).comp tendsto_comap
    filter_upwards [hm.eventually (gt_mem_nhds hε)] with x hx
    simp only [sub_zero,id_eq]
    exact lt_of_le_of_lt (hb x) hx
  have he : comap φ (𝓝 (0 : U)) = 𝓝 (0 : A) := le_antisymm
    (by simpa only [Tendsto,map_id] using ht)
    (tendsto_iff_comap.mp (φ.continuous.tendsto' _ _ (map_zero φ)))
  constructor
  rw [uniformity_eq_comap_nhds_zero_swapped,uniformity_eq_comap_nhds_zero_swapped,
    ← he,comap_comap,comap_comap]
  simp only [Function.comp_def,map_sub]

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] {i : K → H}
  [FirstCountableTopology A] [FirstCountableTopology U] [CompleteSpace A] [CompleteSpace U]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [LocallyConvexSpace ℝ U] [T2Space U]

/-- A second route through Lemma 7.8 for models satisfying the Sobolev
criterion. Only the common contragredient needs a compact multiplicity bound. -/
theorem Sobolev.equiv (h : Sobolev B φ j)
    (b : QuotientDual.Paired π σ B) (c : QuotientDual.Paired π ρ C)
    (hφ : ∀ x a, C x (φ a) = B x a)
    (ha : Admissible dk i π) (hs : (Kernels.algebra (K := K)).SeparatesPoints)
    (hA : ∀ x, Continuous fun k ↦ σ (i k) x)
    (hU : ∀ u, Continuous fun k ↦ ρ (i k) u)
    (h₁ : ∀ u, ρ (i 1) u = u) :
    ∃ e : A ≃L[ℂ] U, (∀ a, e a = φ a) ∧ ∀ g a, e (σ g a) = ρ g (e a) := by
  have hd := dense_of_admissible b c hφ ha hs hA hU h₁
  have hc := (h.uniform c.continuous hφ).isComplete_range.isClosed
  apply paired_equiv b c hφ
  intro u
  change u ∈ Set.range φ
  rw [← hc.closure_eq]
  exact hd u

end BMSZ.Analysis.OpenCell
