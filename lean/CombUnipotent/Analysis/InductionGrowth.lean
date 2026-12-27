import CombUnipotent.Analysis.ActualExtensionQuotient
import CombUnipotent.Analysis.ActualMarginsRows
import CombUnipotent.Analysis.LiftModel

/-!
# Growth on the same quotient as unitarity in Theorem 10.9

The source of a one-row step is compact. In that case the input rate
can be increased before integration. With two rows the rate obtained
at the previous step already suffices.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory RootDensity BMSZ.Analysis.Positive
variable {a s : Signature} {μ : ℝ}
  {G H M : Type*} [MeasurableSpace G] {dg : Measure G} [Group H]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  [TopologicalSpace M] [CompactSpace M] {l : ℕ}
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {r : Seminorm ℂ U}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)} {C : ℝ}
  {Ξ : Coord s.rank → ℝ}

/-- On a zero-rank source all real exponents give the same estimates. -/
theorem rank_zero_bound {n : ℕ} {Ξ U : Coord n → ℝ} {c : ℝ} (hz : n = 0)
    (h : IsBounded c μ Ξ U) (η : ℝ) : IsBounded c η Ξ U := by
  subst n
  obtain ⟨k,d,hk,h⟩ := h
  exact ⟨k,d,hk,fun t ↦ by simpa [psi] using h t⟩

/-- The numerical induction alternatives. -/
inductive GrowthStep (s a : Signature) (μ : ℝ) : Prop where
  | last (x : ℕ) (ha : a.kind = s.kind.dual) (hx : 0 < x)
      (hs : (s.dim : ℝ) = x + s.kind.shift) (h₀ : (a.dim : ℝ) = a.kind.shift) (hm : μ = 0)
  | more (t : Signature) (x y : ℕ) (ys : List ℕ) (h : ActualMargins.Rows s a t x y ys)
      (hm : μ = t.dim - a.kind.nu a.dim)

namespace GrowthStep

theorem margins (h : GrowthStep s a μ) :
    a.kind = s.kind.dual ∧
    (a.rank = 0 ∨ a.kind.delta ≤ μ + s.dim - a.kind.nu a.dim) ∧
    a.kind.nu a.dim + a.kind.extra ≤ s.dim ∧ a.kind.nu a.dim + a.kind.extra - s.dim < μ ∧
    -s.kind.p₀ s.dim a.dim - 1 < μ := by
  cases h with
  | last x ha hx hs h₀ hm =>
    obtain ⟨hz,hd,ho,hk⟩ := ActualMargins.one_row ha hx hs h₀
    exact ⟨ha,Or.inl hz,hd,hm.symm ▸ ho,hm.symm ▸ hk⟩
  | more t x y ys hr hm =>
    obtain ⟨hd,_,_,hsize,ho,hk,_⟩ := hr.theorem_10_9
    rw [hm]
    have he : a.kind.delta = s.kind.delta := by rw [hr.src,Kind.delta,Kind.delta,Kind.dual_mult]
    exact ⟨hr.src,Or.inr (he.le.trans hd),hsize,ho,hk⟩

theorem adjusted (h : GrowthStep s a μ)
    (D : Data dg a.kind a.rank a.dim s.dim μ) :
    ∃ η : ℝ, a.kind.delta ≤ η + s.dim - a.kind.nu a.dim ∧ IsBounded a.kind.mult η D.Ξ D.U := by
  rcases h.margins.2.1 with he|he
  · exact ⟨a.kind.delta - s.dim + a.kind.nu a.dim,by linarith,rank_zero_bound he D.bounded _⟩
  · exact ⟨μ,he,D.bounded⟩

/-- The exponent in Theorem 10.9 for an arbitrary realization of the
first pairing. In particular the one constructed in Theorem 6.15 works. -/
theorem growth (h : GrowthStep s a μ)
    (D : Data dg a.kind a.rank a.dim s.dim μ)
    (Y : HC s.kind.alpha s.kind.beta (s.kind.nu s.dim) Ξ)
    (I : MatrixIntegral dg A B P Q C) (T : Target H B) (t : H → Coord s.rank)
    (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    (m : M → Model l →ₗ[ℝ] Model l) (hc : Continuous fun z : Model l × M ↦ m z.2 z.1)
    (u : F →L[ℝ] Model l) (v : V →L[ℝ] Model l)
    (hB : ∀ h g y z, InModel m (u y) (v z) a.kind.mult s.dim a.dim (t h) (D.T.coord g)
      (B g (T.act h y) z))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ d : ReducedBound I.form (T.onTensor E) t s.kind.mult
        (a.dim - s.kind.nu s.dim) Ξ, ∀ h z, d.act h z = T.onQuotient I h z := by
  have he : a.kind.mult = s.kind.mult := by rw [h.margins.1,Kind.dual_mult]
  rw [← he]
  obtain ⟨η,he',hη⟩ := h.adjusted D
  obtain ⟨W,hW,hpos,hle,hb⟩ := ActualExtension.regularize (Data.mult_pos a.kind).le D.H hη
  let X : Input a.kind.mult (a.kind.mult^2) (a.kind.nu a.dim) η D.Ξ D.J W :=
    ⟨Data.mult_pos _,D.H,D.Y,fun _ ↦ (hpos _).le,hb⟩
  have hA' : CoeffBound A p r (W ∘ D.T.coord) := fun g x u ↦
    (hA g x u).trans (mul_le_mul_of_nonneg_left (hle _)
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  have hh : HC (a.kind.mult / 2) (a.kind.mult ^ 2) (s.kind.nu s.dim) Ξ := by rw [he]; exact Y
  obtain ⟨q,w,hq,hw,hq'⟩ := oscillator_coeffBound m hc u v
  have hB' (k : H) := hq' (fun g ↦ (B g).comp (T.act k).toLinearMap)
    (fun _ ↦ t k) D.T.coord (hB k)
  have hz := I.proposition_6_12 X hh D.T hW.measurable (sq_nonneg _)
    (show a.kind.mult^2 = a.kind.mult/2 * a.kind.delta by rw [Kind.delta]; ring)
    rfl (a.kind.delta_pos.trans_le he') hp hq hr hw hA' (fun k ↦ T.act k)
    (fun k ↦ T.dual k⁻¹) t T.adjoint_coeff (fun k ↦ hB' k) hm
  rw [loss_zero he', sub_zero] at hz
  obtain ⟨d⟩ := hz
  refine ⟨d,?_⟩
  intro k z
  obtain ⟨x,rfl⟩ := I.form.ker.mkQ_surjective z
  exact d.act_mk k x

end GrowthStep
end BMSZ.Analysis
