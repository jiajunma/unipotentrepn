import CombUnipotent.Analysis.OpenCellCompactOneParamType

/-! # Theorem 7.5 with the group charts and the character restrictions deduced from matrices -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
open Closure Induction Induction.Packing Kernel

variable {G H X E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H H F W χ ρ} {N : Induction.Model H H V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U}
  {K : Picture M X} {L : Picture N X}

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

variable {Q : Type*} [Group X] [IsTopologicalGroup X] [SecondCountableTopology X]
  [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : X →* H} {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}
  {P : Set (ℝ → X)}
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]

variable {F' V' : Type*}
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [UniformSpace V'] [IsUniformAddGroup V']
  [PolynormableSpace ℂ V'] [FirstCountableTopology V'] [CompleteSpace V']
  [FirstCountableTopology E]
  {S' : G → Pairing F' V'}


variable {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [BorelSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}
variable {L₁ : Type*} [Group L₁] [TopologicalSpace L₁] [MeasurableSpace L₁]
  [OpensMeasurableSpace L₁] [CompactSpace L₁] {dl : Measure L₁}
  [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
  {ι : L₁ →* X} {i₁ : L₁ →* G} {P₁ : Set (ℝ → L₁)}


local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
local instance : IsUniformAddGroup (fixed N.δ) := .comap (fixed N.δ).toAddSubgroup.subtype
open scoped InnerProductSpace

variable [T2Space G] [IsTopologicalGroup G] [FirstCountableTopology U]
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
  [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
  {S₀ : Type*} [Group S₀] [TopologicalSpace S₀] [IsTopologicalGroup S₀]
  [LocallyCompactSpace S₀] [SecondCountableTopology S₀] [T2Space S₀]
  [MeasurableSpace S₀] [BorelSpace S₀]
  {ds : Measure S₀} [ds.IsHaarMeasure]
  {η : S₀ →* H} {m : G →* H}
  {U₀ D₀ Z₀ : Type*}
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [FiniteDimensional ℝ U₀]
  [NormedAddCommGroup D₀] [InnerProductSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  {A₀ : G →* (U₀ →L[ℝ] U₀)} {B₀ : H →* (D₀ →L[ℝ] D₀)}
  {Q₀ : Gram.Parabolic m η i} {Y : Gram.Witt Q₀ A₀ B₀ Z₀}
  {I J₀ I₀ X₀ Y₀ T : Type*}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → H}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : H → Y₀} {C C'₁ : Bundle pr I V₀}
  {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

variable [IsFiniteMeasure dk₁] [dk₁.IsOpenPosMeasure]

open RootDensity
variable {s₁ s₂ o : Signature} {κ₀ : ℕ} {ν₀ β : ℝ} {α : Type*}


variable {J : Type*} [Group J] [Group K₁] [IsTopologicalGroup K₁]
  [SecondCountableTopology K₁] [dk₁.IsMulRightInvariant]
  {π₀ : J →* (F' →L[ℂ] F')} {σ₀ : J →* (V' →L[ℂ] V')}
  {i₀ : K₁ →* J} {m₁ : G →* J} {m₂ : H →* J}
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space K₁] [dk₁.IsMulLeftInvariant]
  {P₀ : Subgroup J}
  {T₁ : J →* ((U₀ × D₀) →L[ℝ] (U₀ × D₀))} {I₁ : Type*}
  {f : F' → H → ℂ} {f' : V' → H → ℂ}
variable [SecondCountableTopology H] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] {c₁ c₂ : P₀ →* ℂ}
  [MeasurableSpace J] [BorelSpace J]

variable [LocallyCompactSpace G] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 4500000 in
open Diagonal.Forms in
theorem defining_7_5
    (χ₀ : S₀ →* ℂ)
    (R : TargetSections K Y ds (targetScalar χ₀) r₀ C F₀ I₀ X₀ Z₁)
    (R' : TargetSections L Y ds (targetScalar (fun x ↦ (χ₀ x)⁻¹)) r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hY : Stabilizers Y i₁ ι)
    (hdef : DefiningType A₀ T₁) (hkerH : {h | B₀ h = 1}.Finite)
    (horth : Orthogonal T₁ i₀) (hfaith : Function.Injective i₀)
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S₀))
    (hm : Continuous m) (hi : Continuous i) (hpr : Continuous pr)
    (hK₀ : Continuous i₀)
    (dp : Measure P₀) [dp.IsHaarMeasure]
    (dj : Measure J) [dj.IsHaarMeasure] [dj.IsInvInvariant]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.IsInvInvariant]
    (hcentral : ∀ h, B₀ h = 1 → h ∈ Q₀.R)
    (hM : Diagonal Y P₀ T₁ m₁ m₂)
    (h₀ : Continuous i₁) (hc₁ : Continuous m₁) (hc₂ : Continuous m₂)
    (D₁ : Diagonal.Forms Y T₁ I₁) (W₀ : Hyperbolic.Space D₁.b)
    (hd₀ : ∀ x y, D₁.d x y = W₀.form x y)
    (hsize : Module.finrank ℝ D₀ = Module.finrank ℝ U₀ + 2 * Module.finrank ℝ Z₀)
    (hor : ∀ x y, ⟪W₀.R x,W₀.R y⟫_ℝ = ⟪x,y⟫_ℝ)
    (hmiddle : ∀ x, ∃ y, W₀.R (Y.j x) = Y.j y)
    (hI : D₁.Image i₀ m₂)
    (hT : Continuous T₁) (hK : Diagonal.Components i₀ T₁)
    (L₁ : Values P₀ i₀ m₂ W₁.left f) (L₂ : Values P₀ i₀ m₂ W₁.dual f')
    {X' : Type*} [AddCommGroup X'] [Module ℂ X'] (E' : (D₁.planeDatum W₀ hmiddle).Paper X')
    (ψ : P₀ →* ℂ) (hψ : Continuous ψ) (hν : D₁.HasExponent W₀ hmiddle hM E' ψ ν₀)
    (hI₁ : c₁ = D₁.induce W₀ hmiddle hM ψ)
    (hI₂ : c₂ = D₁.induce W₀ hmiddle hM (reciprocal ψ))
    (hsmall : ∀ s, η s ∈ Q₀.R → ψ (smallLift hM s) = χ₀ s)
    (hN : FaithfulRadical Q₀ B₀)
    (hgen : Genuine hM ψ ρ)
    (hχ : ∀ g, ψ (diagonalLift hM g) = χ g)
    (hπ₀ : ∀ g x t, L₁.value (π₀ g x) t = L₁.value x (t*g))
    (hσ₀ : ∀ g x t, L₂.value (σ₀ g x) t = L₂.value x (t*g))
    (hl : Function.Injective L₁.value) (hr' : Function.Injective L₂.value)
    (hc₁' : ∀ t : P₀, L₁.scalar t = c₁ t) (hc₂' : ∀ t : P₀, L₂.scalar t = c₂ t)
    (hs₁ : FullScalar W₁.left (P₀.comap i₀) (Extension.restriction i₀ c₁) (Extension.smooth {d | Direction d}))
    (hs₂ : FullScalar W₁.dual (P₀.comap i₀) (Extension.restriction i₀ c₂) (Extension.smooth {d | Direction d}))
    (hL : ∀ x, Continuous fun k ↦ π₀ (i₀ k) x)
    (hR : ∀ y, Continuous fun k ↦ σ₀ (i₀ k) y)
    (hmove : ∀ g k, i₀ k * m₁ g * (i₀ ((W₁.action g).move k))⁻¹ ∈ P₀)
    (hw₀ : ∀ g k, W₁.ρ g k = L₁.scalar (i₀ k * m₁ g * (i₀ ((W₁.action g).move k))⁻¹))
    (hd : ∀ w, Continuous fun g ↦ M.δ g w) (hd' : ∀ w, Continuous fun g ↦ N.δ g w)
    (hρ : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hinv : ∀ g x y, B (ρ g x) (σ g y) = B x y)
    (hA' : ∀ g x y, A g x y = B (ρ g x) y)
    (hι : Continuous ι)
    (hU : Admissible dl i₁ σ)
    (hB : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
    (hj : Function.Injective j) (hv : Function.Injective v)
    (hdj : DenseRange j) (hdv : DenseRange v)
    (h₁ : ∀ x, ρ 1 x = x) (h₂ : ∀ y, σ 1 y = y)
    (hj' : ∀ l x, ‖j (ρ (i₁ l) x)‖ = ‖j x‖)
    (hv' : ∀ l y, ‖v (σ (i₁ l) y)‖ = ‖v y‖)
    (hA : SmoothTopology (ρ ∘ i₁) P₁ (normA j))
    (hD : SmoothTopology (σ ∘ i₁) P₁ (normD v))
    {Y₁ : Set (ℝ → H)} {Y₂ : Set (ℝ → G)}
    (C₁ : Frame m η i P Y₁ Y₂) (hY₁ : ∀ d ∈ Y₁, Direction d)
    (hw : WeakOn ρ Y₂) (hw' : WeakOn σ Y₂)
    (hT₁ : R.Differential Y₁) (hT₂ : R'.Differential Y₁)
    (hP : ∀ d ∈ P₁, Direction d) (g : Conjugation ι P₁ P) (ch : Chart ν P)
    (hP₀ : ∀ p ∈ P, Direction p)
    (hσ : Regular i {d | Direction d} M.L) (hπ : Regular i {d | Direction d} N.L)
    (hs : (Kernels.algebra (K := X)).SeparatesPoints)
    (hτ : Regular i {d | Direction d} (π₀ ∘ m₂)) (hτ' : ∀ d, Direction d → Smooth ((σ₀ ∘ m₂) ∘ d))
    (hr : ∀ x, Continuous fun g ↦ ρ g x)
    (Λ : GrowthInput μ dk₁ W₁ s₁ s₂ o κ₀ ν₀)
    (d : RadialPolynomial.Geometry Λ.T.coord α)
    (h : QuotientDual.Bounded d s₁.kind.mult β Λ.Ξ ρ B)
    (hβ : 2*|ν₀| - κ₀ - s₁.kind.mult < β) :
    (∀ g x y, S' g x y = S' 1 (π₀ (m₁ g) x) y) ∧
    (∀ x y, S' 1 x y = ∫ k, W₁.left x k * W₁.dual y k ∂dk₁) ∧
    CompactSource dk₁ i₀ π₀ σ₀ (S' 1) ∧
    IntegralTests.Presents μ A (S' 1) (π₀ ∘ m₁) (π₀ ∘ m₂) M.target ∧
    ∃ c : ℝ≥0, 0 < c ∧ ∃ B₁ : Pairing (fixed M.δ) (fixed N.δ),
      (∀ x y, B₁ x y = ∫ k, B (K.ev k x) (L.ev k y) ∂c • ν) ∧
      CompactSource (c • ν) i M.target N.target B₁ := by
  have hker := lift_central_kernel (Y := Y) hcentral
  have hrad := D₁.radical_input W₀ hd₀ hsize hM hY hI hker hN ψ χ₀
  have hquad := D₁.quadratic_type W₀ hor hmiddle hd₀ hM hI hsize E' ψ hT hdef hχ
  have := D₁.tangent_complete W₀
  obtain ⟨ht,hdc⟩ := D₁.transverse_input W₀ hor hmiddle hd₀ hM hI hsize E' hT hc₂
    hdef.finite hkerH
  have hdc₁ : DifferentiableAt ℝ (c₁ ∘ ht.left) 0 := by
    apply hdc
    rw [hI₁]
    exact D₁.induce_continuous W₀ hmiddle hM hT hψ
  have hdc₂ : DifferentiableAt ℝ (c₂ ∘ ht.left) 0 := by
    apply hdc
    rw [hI₂]
    exact D₁.induce_continuous W₀ hmiddle hM (ψ := reciprocal ψ) hT (hψ.comp continuous_inv)
  obtain ⟨u,hprod,⟨hchart⟩⟩ := D₁.target_chart W₀ hmiddle hd₀ hM hI hT hc₂ hkerH
  have hkd₀ (d : ℝ → H) (h : Direction d) : ContDiff ℝ ∞ (B₀ ∘ d) :=
    OneParam.smooth B₀ (continuous_right hM hT hc₂) h
  have hk₁ : {k | T₁ (i₀ k) = 1}.Finite := hdef.finite.preimage hfaith.injOn
  obtain ⟨u₀,hk,⟨hframe⟩⟩ := D₁.compact_chart W₀ hd₀ hI hT hK₀ hk₁ horth
  have hkd (d : ℝ → K₁) (h : Direction d) : ContDiff ℝ ∞ ((T₁.comp i₀) ∘ d) :=
    OneParam.smooth (T₁.comp i₀) (hT.comp hK₀) h
  have hdir (d : ℝ → K₁) (h : d ∈ {d | Direction d}) : Direction d := h
  have heq := Extension.smooth_eq_ordinary
    (E := D₁.compactTangent W₀) (A := ((U₀ × D₀) →L[ℝ] (U₀ × D₀))) (R := T₁.comp i₀) hk hframe (hT.comp hK₀) hdir hkd
  rw [heq] at hs₁ hs₂
  have hp (d : ℝ → X) (h : d ∈ P) := Direction.map i hi (hP₀ d h)
  have hn (d : ℝ → X) (h : d ∈ P) := (hp d h).inverse
  exact normalized_7_5 χ₀ R R' hY hdef.finite.isCompact hkerH.isCompact hη hf hm hi hpr hK₀
    dp dj dh hker hM h₀ hc₁ hc₂ D₁ W₀ hd₀ hsize hor hmiddle hI hT hK L₁ L₂ E'
    ψ hψ hν hI₁ hI₂ hsmall hrad hgen hχ hquad hπ₀ hσ₀ hl hr' hc₁' hc₂'
    hprod hchart hkd₀ ht hdc₁ hdc₂ hdir hk hframe hkd hs₁ hs₂ hL hR hmove hw₀ hd hd' hρ
    hinv hA' hι hU hB hj hv hdj hdv h₁ h₂ hj' hv' hA hD C₁ hY₁ hw hw' hT₁ hT₂ hP
    g ch hp hn hσ hπ hs hτ hτ' hr Λ d h hβ

end Compact
end BMSZ.Analysis.OpenCell
