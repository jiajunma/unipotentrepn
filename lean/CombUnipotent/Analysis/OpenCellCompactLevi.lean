import CombUnipotent.Analysis.OpenCellCompactAdjoint

/-! # Fibre derivatives and right translation on the compact induced picture -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction
open scoped InnerProductSpace

variable {G H Y E F W K Q L : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E}
  {M : Induction.Model H Y F W χ ρ}
  [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {P : Picture M K}
variable [Group K] [Group L] [TopologicalSpace L]
  {i : K →* H} {i₁ : L →* G} {ι : L →* K}
  {P₁ : Set (ℝ → L)} {P₂ : Set (ℝ → K)} {Z : Set (ℝ → H)}
open Closure

/-- Two base point identities in a compact model for parabolic induction. -/
structure Levi (P : Picture M K) (i : K →* H) (i₁ : L →* G) (ι : L →* K) : Prop where
  translate : ∀ k x, M.b (i k) (P.base x) = P.base (x*k)
  fibre : ∀ l, M.a (i₁ l) (P.base (ι l)) = P.base 1

omit [CompactSpace K] [TopologicalSpace L] in
theorem Levi.identity (h : Levi P i i₁ ι) (k) :
    M.b (i k) (P.base 1) = P.base k := by rw [h.translate,one_mul]

omit [CompactSpace K] [TopologicalSpace L] in
theorem Levi.dense (h : Levi P i i₁ ι) (hd : DenseRange (P.ev 1)) (k) :
    DenseRange (P.ev k) := by
  intro v
  apply closure_mono _ (hd v)
  rintro _ ⟨w,rfl⟩
  exact ⟨M.target (i k⁻¹) w,by rw [ev_mul h.translate,mul_inv_cancel]⟩

omit [CompactSpace K] in
theorem Levi.curve (h : Levi P i i₁ ι) (hc : ∀ g, χ g * χ g = 1)
    {d : ℝ → L} (hd : Direction d) (t) (w : fixed M.δ) :
    P.ev 1 (M.target (i (ι (d t))) w) = ρ (i₁ (d t)) (P.ev 1 w) := by
  have he : χ (i₁ (d t)) = 1 := by
    conv_lhs => rw [← add_halves t,hd.add,map_mul,map_mul]
    exact hc _
  change M.fib.ev (P.base 1) (M.R (i (ι (d t))) w.val) = _
  rw [M.rightW,h.identity,← w.property (i₁ (d t)), M.fib.action,h.fibre,he,
    one_smul]
  rfl

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype

variable [T2Space E] [PolynormableSpace ℂ W] [T2Space W] [CompleteSpace W] [FirstCountableTopology W]
  [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
  {ν : Measure K} [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
  {τ : ℂ →+* ℂ} [RingHomIsometric τ] {j : E →SL[τ] Q}

set_option maxHeartbeats 800000 in
theorem Levi.topology (h : Levi P i i₁ ι) (hc : ∀ g, χ g * χ g = 1)
    (hd : ∀ d ∈ P₁, Direction d) (g : Conjugation ι P₁ P₂) (c : Chart ν P₂)
    (ht : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (hp : ∀ p ∈ P₂, i ∘ p ∈ Z) (hσ : Regular i Z M.target)
    (hs : SmoothTopology (ρ ∘ i₁) P₁ ((normSeminorm ℂ Q).comp j.toLinearMap))
    (hJ : Jets (P.ev 1) (M.target.comp i) P₂) :
    SmoothTopology (M.target ∘ i) P₂ (meanNorm ν (sections P j)) := by
  have : FirstCountableTopology (fixed M.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ W Subtype.val
  have : CompleteSpace (fixed M.δ) := fixed_closed.isComplete.completeSpace_coe
  have hw : WeakOn (M.target.comp i) P₂ := fun p hP x l ↦
    (hσ.smooth _ (hp _ hP) x l).of_le (by simp)
  apply c.topology hw ht
  · intro k x w
    change j (P.ev x (M.target (i k) w)) = j (P.ev (x*k) w)
    rw [ev_mul h.translate]
  apply hJ.uniform hs
  · apply g.transfer hσ.compact hw
    intro d hD
    exact h.curve hc (hd _ hD)
  · intro w k
    change j (P.ev k w) = j (P.ev 1 (M.target (i k) w))
    rw [ev_mul h.translate,one_mul]
end Compact
end BMSZ.Analysis.OpenCell
