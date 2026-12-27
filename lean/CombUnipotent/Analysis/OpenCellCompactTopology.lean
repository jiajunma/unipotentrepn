import CombUnipotent.Analysis.OpenCellCompactSobolev

/-! # Passing from uniform differential tests to the Hilbert smooth topology -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E Q : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {τ : ℂ →+* ℂ} {j : E →SL[τ] C(K,Q)}
  {P : Set (ℝ → K)}
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {ν : Measure K} [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]

omit [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [T2Space E] [CompleteSpace E] [FirstCountableTopology E] in
theorem change_norm {H : Type*} {S : H → E →L[ℂ] E} {V : Set (ℝ → H)}
    {p q : Seminorm ℂ E} (h : SmoothTopology S V p)
    {n : ℕ} {T : Fin n → E →L[ℂ] E} {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ i, Word S V (T i))
    (hb : ∀ u r, 0 ≤ r → (∀ i, q (T i u) ≤ r) → p u ≤ C*r) :
    SmoothTopology S V q := by
  constructor
  intro s hs
  obtain ⟨m,R,D,hd,hr,h'⟩ := h.out s hs
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  refine ⟨n*m,fun i ↦ (T (e.symm i).1).comp (R (e.symm i).2),D*C,
    mul_nonneg hd hc,fun _ ↦ (ht _).comp (hr _),fun u r hu h₀ ↦ ?_⟩
  rw [mul_assoc]
  apply h' _ _ (mul_nonneg hc hu)
  intro l
  apply hb _ _ hu
  intro k
  simpa only [e.symm_apply_apply,ContinuousLinearMap.comp_apply] using! h₀ (e (k,l))

def uniformNorm (j : E →SL[τ] C(K,Q)) [RingHomIsometric τ] : Seminorm ℂ E :=
  (normSeminorm ℂ C(K,Q)).comp j.toLinearMap

def meanNorm (ν : Measure K) [IsFiniteMeasure ν] (j : E →SL[τ] C(K,Q))
    [RingHomIsometric τ] : Seminorm ℂ E :=
  (normSeminorm ℂ (Lp Q 2 ν)).comp ((ContinuousMap.toLp 2 ν ℂ).comp j).toLinearMap

variable [RingHomIsometric τ]

theorem Chart.topology (c : Chart ν P)
    (hσ : WeakOn σ P)
    (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (he : ∀ k x y, j (σ k y) x = j y (x*k))
    (h : SmoothTopology σ P (uniformNorm j)) :
    SmoothTopology σ P (meanNorm ν j) := by
  obtain ⟨_,_,_,hc,ht,hb⟩ := c.sup_bound hσ hτ he
  exact change_norm h hc ht hb

omit [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
  [FirstCountableTopology E] in
theorem larger_group {H I : Type*} {S : H → E →L[ℂ] E}
    {V : Set (ℝ → H)} {V' : Set (ℝ → I)} {q : Seminorm ℂ E}
    {i : I → H} (hi : ∀ p ∈ V', i ∘ p ∈ V)
    (h : SmoothTopology (S ∘ i) V' q) : SmoothTopology S V q := by
  constructor
  intro p hp
  obtain ⟨n,T,C,hc,ht,hb⟩ := h.out p hp
  refine ⟨n,T,C,hc,fun l ↦ ?_,hb⟩
  have aux {A} (hw : Word (S ∘ i) V' A) : Word S V A := by
    induction hw with
    | identity => exact .identity
    | derivative h hd => exact .derivative (hi _ h) hd
    | comp _ _ h₁ h₂ => exact .comp h₁ h₂
  exact aux (ht l)

end Compact
end BMSZ.Analysis.OpenCell
