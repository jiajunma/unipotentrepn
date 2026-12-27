import CombUnipotent.Analysis.OpenCellCompactDualSource

/-! # Admissibility and the explicit dual on the induced target -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Induction Induction.Packing Kernel

variable {G H X E F W U V D : Type*} [Group G] [Group H]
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
  {M : Induction.Model H H F W χ ρ} {N : Induction.Model H H V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U} {S : G → Pairing F V}
  {K : Picture M X} {L : Picture N X}

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ] [MeasurableMul₂ G] [MeasurableInv G]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

variable {Q : Type*} [Group X] [IsTopologicalGroup X] [SecondCountableTopology X]
  [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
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
  {τ : H → F' →L[ℂ] F'} {a : F →L[ℂ] F'} {b : V →L[ℂ] V'}

variable {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [OpensMeasurableSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}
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
  [WeaklyLocallyCompactSpace S₀] [SigmaCompactSpace S₀]
  [MeasurableSpace S₀] [MeasurableMul S₀] [OpensMeasurableSpace S₀]
  {ds : Measure S₀} [ds.IsMulLeftInvariant] [ds.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds]
  {η : S₀ →* H} {m : G →* H} {θ θ' : S₀ → ℂ}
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



set_option maxHeartbeats 3000000 in
theorem target_source
    (c : Comparison K L μ ν B A S)
    {r : Seminorm ℂ (CompletedTensor E F)} {s : Seminorm ℂ (CompletedTensor U V)}
    {C₀ : ℝ} (I : MatrixIntegral μ A S r s C₀)
    (ha : ∀ h g x y, S g (M.L h x) y = S g x (N.L h⁻¹ y))
    (R : MatrixData K Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (R' : MatrixData L Y ds θ' r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hY : Stabilizers Y i₁ ι)
    (hA₀ : IsProperMap (graph A₀)) (hB₀ : IsProperMap (graph B₀))
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S₀))
    (hm : Continuous m) (hi : Continuous i) (hpr : Continuous pr)
    {δ : ℝ} (hθ : ∀ s, θ s * θ' s = ↑(|(Gram.restriction Y.l (B₀ (η s))).det| ^ δ))
    (hι : Continuous ι) (hc : Continuous (fun k ↦ χ (i₁ k)⁻¹))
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
    (C₁ : Frame m η i P Y₁ Y₂) (hY₁ : Y₁ ⊆ Z)
    (hw : WeakOn ρ Y₂) (hw' : WeakOn σ Y₂)
    (hT₁ : R.Differential Y₁) (hT₂ : R'.Differential Y₁)
    (hP : ∀ d ∈ P₁, Direction d) (g : Conjugation ι P₁ P) (ch : Chart ν P)
    (hp : ∀ p ∈ P, (i ∘ p) ∈ Z) (hn : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ Z)
    (hσ : Regular i Z M.L) (hπ : Regular i Z N.L)
    (hs : (Kernels.algebra (K := X)).SeparatesPoints) :
    CompactSource ν i M.target N.target (c.compact.form ν) := by
  obtain ⟨d,s,h⟩ := R.produce (μ := μ) hA₀ hB₀ hη hf hm hi hpr c.quadratic c.left
  obtain ⟨d',s',h'⟩ := R'.produce (μ := μ) hA₀ hB₀ hη hf hm hi hpr c.quadratic c.right
  have he (l x y) : ⟪v (σ (i₁ l) y),j (ρ (i₁ l) x)⟫_ℂ = ⟪v y,j x⟫_ℂ := by
    simpa only [mul_one,h₁,h₂,hB] using c.invariant x y (i₁ l) 1
  have hd (w : fixed N.δ) (a : fixed M.δ) (x y : X)
      (he' : flag Y (i x) = flag Y (i y)) :
      dist (v (L.ev x w)) (j (K.ev x a)) = dist (v (L.ev y w)) (j (K.ev y a)) := by
    obtain ⟨l,t,k,ht,ht'⟩ := flags hY R.cosets he'
    simp only [Picture.ev,ContinuousLinearMap.comp_apply,R.base,R'.base]
    exact representative_distance (fibre_distance c.quadratic hj' hv' he)
      (fun y ↦ M.fib.ev y a.val) (fun y ↦ N.fib.ev y w.val)
      (R.equivariance a) (R'.equivariance w) (R.equivariant a) (R'.equivariant w)
      ht' (opposite Y hB₀.continuous hi R.modulus hθ ht)
  have hJ := R.compact_jets μ hA₀ hB₀ hη hf hm hi hpr c.quadratic c.left
    C₁ hw hT₁ hY₁ hp hσ
  have hJ' := R'.compact_jets μ hA₀ hB₀ hη hf hm hi hpr c.quadratic c.right
    C₁ hw' hT₂ hY₁ hp hπ
  have hs₁ := s.open_surjective.2
  have hs₂ := s'.open_surjective.2
  have hl : Regular i Z M.target := hσ.quotient hs₁ d.equivariant
  have hr : Regular i Z N.target := hπ.quotient hs₂ d'.equivariant
  have l := R.levi hY
  have r₀ := R'.levi hY
  have hm : QuotientDual.FiniteMultiplicity i N.target :=
    compact_induction L hι hU hc r₀.identity r₀.fibre
  obtain ⟨u,w,b,h₃,h₄,h₅,h₆,h₇⟩ := metric (ν := ν) c.compact
    ((flag_continuous Y hB₀.continuous).comp hi) hdj hdv
    (l.dense h) (r₀.dense h') (R.flagSection s) (R'.flagSection s') hd l.translate hB hj hv
  have : FirstCountableTopology (fixed M.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ W Subtype.val
  have : CompleteSpace (fixed M.δ) :=
    (fixed_closed (δ := M.δ)).isComplete.completeSpace_coe
  have : FirstCountableTopology (fixed N.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ D Subtype.val
  have : CompleteSpace (fixed N.δ) :=
    (fixed_closed (δ := N.δ)).isComplete.completeSpace_coe
  apply dual_source (Closure.induced (dk := ν) c d d' I hs₁ hs₂ ha b h₃ h₄ h₅ _ _ hp hn
    hσ hπ.compact ((finiteMultiplicity_iff i N.target ν).mp hm) hs) hr.compact
  · rw [h₇]
    apply r₀.topology (j := v) c.quadratic hP g ch (Or.inr rfl) hp hr _ hJ'
    exact hD
  · rw [h₆]
    apply larger_group hp
    exact l.topology (j := j) c.quadratic hP g ch (Or.inl rfl) hp hl hA hJ

end Compact
end BMSZ.Analysis.OpenCell
