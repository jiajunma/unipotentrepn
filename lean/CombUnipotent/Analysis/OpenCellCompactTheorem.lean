import CombUnipotent.Analysis.OpenCellCompactPeak

/-! # Theorem 7.5 through the two compact restrictions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Induction

variable {G H X Y Y' E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H Y F W χ ρ} {N : Induction.Model H Y' V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U} {S : G → Pairing F V}
  {K : Picture M X} {L : Picture N X}

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ] [MeasurableMul₂ G] [MeasurableInv G]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (c : Comparison K L μ ν B A S) (d : Extension μ M) (d' : Extension μ N)
  {r : Seminorm ℂ (CompletedTensor E F)} {s : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral μ A S r s C)


variable {Q : Type*} [Group X] [IsTopologicalGroup X] [SecondCountableTopology X]
  [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant] [ν.IsMulLeftInvariant]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : X →* H} {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}
  {P : Set (ℝ → X)} {Z : Set (ℝ → H)}
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]

variable {F' V' : Type*}
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V']
  [FirstCountableTopology E]
  {S' : G → Pairing F' V'}
  {r' : Seminorm ℂ (CompletedTensor E F')} {s' : Seminorm ℂ (CompletedTensor U V')}
  {C' : ℝ} (J : MatrixIntegral μ A S' r' s' C')
  {τ : H → F' →L[ℂ] F'} {a : F →L[ℂ] F'} {b : V →L[ℂ] V'}

variable {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [OpensMeasurableSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}
  {p : Seminorm ℂ E} {q : Seminorm ℂ U} {u : G → ℝ}
variable {L₁ : Type*} [Group L₁] [TopologicalSpace L₁] [MeasurableSpace L₁]
  [OpensMeasurableSpace L₁] [CompactSpace L₁] {dl : Measure L₁}
  [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
  {ι : L₁ →* X} {i₁ : L₁ →* G} {P₁ : Set (ℝ → L₁)}
  {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {z : X → T}

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
local instance : IsUniformAddGroup (fixed N.δ) := .comap (fixed N.δ).toAddSubgroup.subtype
open scoped InnerProductSpace

include c d d' J in
set_option maxHeartbeats 2000000 in
theorem theorem_7_5
    (sl : IsOpenMap d.map ∧ Function.Surjective d.map)
    (sr : IsOpenMap d'.map ∧ Function.Surjective d'.map)
    (ha : ∀ h x, a (M.L h x) = τ h (a x))
    (l : Levi K i i₁ ι) (r₀ : Levi L i i₁ ι)
    (hι : Continuous ι) (hc : Continuous (fun k ↦ χ (i₁ k)⁻¹))
    (hU : Admissible dl i₁ σ)
    (hB : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
    (hj : Function.Injective j) (hv : Function.Injective v)
    (hdj : DenseRange j) (hdv : DenseRange v)
    (hA : SmoothTopology (ρ ∘ i₁) P₁ (normA j))
    (hD : SmoothTopology (σ ∘ i₁) P₁ (normD v))
    (he : DenseRange (K.ev 1)) (he' : DenseRange (L.ev 1))
    (hz : Continuous z) (hK : FlagSection K z) (hL : FlagSection L z)
    (hf : ∀ w c x y, z x = z y →
      dist (v (L.ev x w)) (j (K.ev x c)) = dist (v (L.ev y w)) (j (K.ev y c)))
    (hJ : Jets (K.ev 1) (M.target.comp i) P)
    (hJ' : Jets (L.ev 1) (N.target.comp i) P)
    (hP : ∀ d ∈ P₁, Direction d) (g : Conjugation ι P₁ P) (ch : Chart ν P)
    (hp : ∀ p ∈ P, (i ∘ p) ∈ Z) (hn : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ Z)
    (hσ : Regular i Z M.L) (hπ : Regular i Z N.L)
    (hs : (Kernels.algebra (K := X)).SeparatesPoints)
    (hτ : Regular i Z τ)
    (hb : ∀ k g f y, S' g (τ k f) (b y) = S' g f (b (N.L k⁻¹ y)))
    (D₁ : Data μ W₁ A S a b p q u)
    (hl : TestsOn dk₁ a W₁.left) (hr : TestsOn dk₁ b W₁.dual) :
    ∃ g : (fixed M.δ) ≃L[ℂ] Star J.form,
      (∀ z, g (d.map z) = J.form.ker.mkQ
        (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a z)) ∧
      ∀ k z, g (M.target k (g.symm (J.form.ker.mkQ z))) =
        J.form.ker.mkQ (Closure.right E (τ k) z) := by
  obtain ⟨_,_,_,⟨I⟩⟩ := D₁.integrals.2
  have h₁ : Regular i Z M.target := hσ.quotient (X := E) (f := d.map) sl.2 d.equivariant
  have h₂ : Regular i Z N.target := hπ.quotient (X := U) (f := d'.map) sr.2 d'.equivariant
  have hm : QuotientDual.FiniteMultiplicity i N.target :=
    compact_induction L hι hU hc r₀.identity r₀.fibre
  obtain ⟨u,w,h,h₃,h₄,h₅,h₆,h₇⟩ := metric (ν := ν) c.compact hz hdj hdv
    (l.dense he) (r₀.dense he') hK hL hf l.translate hB hj hv
  apply comparison (dk := ν) c d d' I J sl sr ha h h₃ h₄ h₅ _ _ hp hn hσ hπ.compact
    ((finiteMultiplicity_iff i N.target ν).mp hm) hs hτ hb D₁ hl hr
  · rw [h₇]
    apply r₀.topology (j := v) c.quadratic hP g ch (Or.inr rfl) hp h₂ _ hJ'
    exact hD
  · rw [h₆]
    apply larger_group hp
    exact l.topology (j := j) c.quadratic hP g ch (Or.inl rfl) hp h₁ hA hJ
end Compact
end BMSZ.Analysis.OpenCell
