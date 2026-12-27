import CombUnipotent.Analysis.OpenCellCompactConjugateOperators

/-! # Restriction of the open-orbit theorem to the actual doubling family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv

namespace Family
variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {β : ℝ} {t : MarkedCycle} (Fₘ : Family AG UG RG s xs q)

variable {E F W U V D : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {ρ : AG.G →* (E →L[ℂ] E)} {σ : AG.G → U →L[ℂ] U}
  {M : Induction.Model UG.G UG.G F W 1 ρ} {N : Induction.Model UG.G UG.G V D 1 σ} {B : Pairing E U}
  {K : Picture M UG.native.K} {L : Picture N UG.native.K}

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]

variable {F' V' : Type}
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [UniformSpace V'] [IsUniformAddGroup V']
  [PolynormableSpace ℂ V'] [FirstCountableTopology V'] [CompleteSpace V']
  [FirstCountableTopology E]
  {S' : AG.G → Pairing F' V'}

variable {W₁ : View RG.dk S'} {P₁ : Set (ℝ → AG.native.K)}
open scoped InnerProductSpace
variable [FirstCountableTopology U]
  {S₀ : Type*} [Group S₀] [TopologicalSpace S₀] [IsTopologicalGroup S₀]
  [LocallyCompactSpace S₀] [SecondCountableTopology S₀] [T2Space S₀]
  [MeasurableSpace S₀] [BorelSpace S₀]
  {ds : Measure S₀} [ds.IsHaarMeasure]
  {η : S₀ →* UG.G} {m : AG.G →* UG.G}
  {U₀ D₀ Z₀ : Type*}
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [FiniteDimensional ℝ U₀]
  [NormedAddCommGroup D₀] [InnerProductSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  {A₀ : AG.G →* (U₀ →L[ℝ] U₀)} {B₀ : UG.G →* (D₀ →L[ℝ] D₀)}
  {Q₀ : Gram.Parabolic m η UG.native.K.subtype} {Y : Gram.Witt Q₀ A₀ B₀ Z₀}
  {I J₀ I₀ X₀ Y₀ T : Type*}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → UG.G}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : UG.G → Y₀} {C C'₁ : Bundle pr I V₀}
  {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

variable {π₀ : RG.G →* (F' →L[ℂ] F')} {σ₀ : RG.G →* (V' →L[ℂ] V')}
  {P₀ : Subgroup RG.G} {T₁ : RG.G →* ((U₀ × D₀) →L[ℝ] (U₀ × D₀))} {I₁ : Type*}
  {f : F' → UG.G → ℂ} {f' : V' → UG.G → ℂ}

set_option maxHeartbeats 4000000 in
/-- Native version of Theorem 7.5 for Theorem 10.2. The scalar character
on the middle group is trivial; the remaining target character is
exactly the small restriction of the inducing character. -/
theorem native_7_5
    (k : Cases s xs) (hsetup : Setup s xs q)
    (ht : t ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (C₀ : MatrixCoordinates AG A₀) (C₂ : MatrixCoordinates UG B₀)
    (C₃ : MatrixCoordinates RG T₁) (hmet : AG.sig.kind = .M → Function.Injective m)
    (D₁ : Diagonal.Forms Y T₁ I₁) (W₀ : Hyperbolic.Space D₁.b)
    (hd₀ : ∀ x y, D₁.d x y = W₀.form x y)
    (a : Fₘ.SplitCoordinates C₀ C₂ C₃ D₁ k)
    (hP₀' : ∀ t, t ∈ P₀ ↔ ∀ u z, ∃ u' z', T₁ t (plane Y u z) = plane Y u' z')
    (hflag : ∀ h, (∀ z, ∃ w, B₀ h (Y.l z) = Y.l w) → h ∈ Q₀.P)
    (ψ : P₀ →* ℂ) (hψ : Continuous ψ)
    (R : TargetSections K Y ds (targetScalar (ψ.comp (smallLift (a.diagonal hP₀')))) r₀ C F₀ I₀ X₀ Z₁)
    (R' : TargetSections L Y ds (targetScalar (fun x ↦ ((ψ.comp (smallLift (a.diagonal hP₀'))) x)⁻¹)) r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S₀))
    (hpr : Continuous pr)
    (dp : Measure P₀) [dp.IsHaarMeasure]
    (hcentral : ∀ h, B₀ h = 1 → h ∈ Q₀.R)
    (hz : Module.finrank ℝ Z₀ = 2 * kappa s xs.sum (q.1+q.2))
    (L₁ : Values P₀ RG.native.K.subtype Fₘ.ι W₁.left f) (L₂ : Values P₀ RG.native.K.subtype Fₘ.ι W₁.dual f')
    {X' : Type*} [AddCommGroup X'] [Module ℂ X'] (E' : (D₁.planeDatum W₀ (a.middle W₀ hd₀)).Paper X')
    (hsign : s = .Cstar ∨ s = .Dstar → E'.s = -1)
    (hpow : D₁.CharacterPower W₀ (a.middle W₀ hd₀) (a.diagonal hP₀') E' ψ s)
    (hN : FaithfulRadical Q₀ B₀)
    (hgen : InductionStep.Genuine AG.native.defining ρ)
    (hdeck : s = .B → ∀ t : P₀, T₁ t = 1 → t ≠ 1 → ψ t = -1)
    (hπ₀ : ∀ g x t, L₁.value (π₀ g x) t = L₁.value x (t*g))
    (hσ₀ : ∀ g x t, L₂.value (σ₀ g x) t = L₂.value x (t*g))
    (hl : Function.Injective L₁.value) (hr' : Function.Injective L₂.value)
    (hc₁' : ∀ t : P₀, L₁.scalar t = (D₁.induce W₀ (a.middle W₀ hd₀) (a.diagonal hP₀') ψ) t)
    (hc₂' : ∀ t : P₀, L₂.scalar t = (D₁.induce W₀ (a.middle W₀ hd₀) (a.diagonal hP₀') (reciprocal ψ)) t)
    (hs₁ : FullScalar W₁.left (P₀.comap RG.native.K.subtype) (Extension.restriction RG.native.K.subtype (D₁.induce W₀ (a.middle W₀ hd₀) (a.diagonal hP₀') ψ)) (Extension.smooth {d | Direction d}))
    (hs₂ : FullScalar W₁.dual (P₀.comap RG.native.K.subtype) (Extension.restriction RG.native.K.subtype (D₁.induce W₀ (a.middle W₀ hd₀) (a.diagonal hP₀') (reciprocal ψ))) (Extension.smooth {d | Direction d}))
    (hL : ∀ x, Continuous fun k ↦ π₀ (RG.native.K.subtype k) x)
    (hR : ∀ y, Continuous fun k ↦ σ₀ (RG.native.K.subtype k) y)
    (hmove : ∀ g k, RG.native.K.subtype k * Fₘ.j g * (RG.native.K.subtype ((W₁.action g).move k))⁻¹ ∈ P₀)
    (hw₀ : ∀ g k, W₁.ρ g k = L₁.scalar (RG.native.K.subtype k * Fₘ.j g * (RG.native.K.subtype ((W₁.action g).move k))⁻¹))
    (hd : ∀ w, Continuous fun g ↦ M.δ g w) (hd' : ∀ w, Continuous fun g ↦ N.δ g w)
    (hinv : ∀ g x y, B (ρ g x) (σ g y) = B x y)
    (hU : Admissible AG.dk AG.native.K.subtype σ)
    (hB : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
    (hj : Function.Injective j) (hv : Function.Injective v)
    (hdj : DenseRange j) (hdv : DenseRange v)
    (hj' : ∀ l x, ‖j (ρ (AG.native.K.subtype l) x)‖ = ‖j x‖)
    (hA : SmoothTopology (ρ ∘ AG.native.K.subtype) P₁ (normA j))
    (hD : SmoothTopology (σ ∘ AG.native.K.subtype) P₁ (normD v))
    (hw : WeakOn ρ {d | Direction d}) (hw' : WeakOn σ {d | Direction d})
    (hT₁ : R.Differential {d | Direction d})
    (hT₂ : R'.Differential {d | Direction d})
    (hP : ∀ d ∈ P₁, Direction d)
    (hσ : Regular UG.native.K.subtype {d | Direction d} M.L) (hπ : Regular UG.native.K.subtype {d | Direction d} N.L)
    (hτ : Regular UG.native.K.subtype {d | Direction d} (π₀ ∘ Fₘ.ι)) (hτ' : ∀ d, Direction d → OpenCell.Closure.Smooth ((σ₀ ∘ Fₘ.ι) ∘ d))
    (hr : ∀ x, Continuous fun g ↦ ρ g x)
    (Λ : AmbientBound W₁ s Fₘ.j)
    (h : QuotientDual.Bounded AG.native.geometry AG.sig.kind.mult β AG.native.profile ρ B)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < β)
    (hcycle : Fₘ.W.has M.target (InducedWeak s xs q t)) :
    Fₘ.SectionInduction ρ B t ⟨F',π₀⟩ (Sections.induced UG M.δ M.target) := by
  have hM := a.diagonal hP₀'
  have hY := a.stabilizers hflag
  have hor := a.isometry W₀ hd₀
  have hmiddle := a.middle W₀ hd₀
  have hI := a.image
  have hT := C₃.cont
  have hK := a.components W₀ hd₀
  have horth := a.orthogonal
  have hsize := Fₘ.dimensions C₀ C₂ k hsetup ht hz
  obtain ⟨hc₁,hm,hι⟩ := a.continuous W₀ hmiddle hM hd₀ hY
  have C₁ := a.frame W₀ hM hd₀ hY hsize hcentral
  have ch := a.chart W₀ hM hd₀
  have g := MatrixAdjoint.conjugation hι hP (a.compact_coordinates W₀ hM hd₀)
  have hT₁' : R.Differential (SplitCoordinates.directions (A := AG) (U := UG) m η) := by
    intro i
    obtain ⟨n,h⟩ := hT₁ i
    exact ⟨n,a.operators W₀ hM hd₀ hY hsize hcentral (ρ := M.L) hσ h⟩
  have hT₂' : R'.Differential (SplitCoordinates.directions (A := AG) (U := UG) m η) := by
    intro i
    obtain ⟨n,h⟩ := hT₂ i
    exact ⟨n,a.operators W₀ hM hd₀ hY hsize hcentral (ρ := N.L) hπ h⟩
  have h₂ (y : U) : σ 1 y = y := by
    apply right_nondegenerate B j v hB hdj hv
    intro x
    have he := hinv 1 x y
    rw [map_one] at he
    exact he
  have hv' := dual_norm hB hdj hinv hj'
  have hdef := (Fₘ.d k).defining C₀ C₃ (Fₘ.phase k)
  have hker := C₂.finite (Fₘ.phase k).target
  have ht' := Fₘ.diagonal_type C₀ C₃ D₁ W₀ hmiddle E' k hsign
  obtain ⟨ha,hb,hm'⟩ := Fₘ.embeddings C₀ C₂ k hM hmet
  obtain ⟨he,_,hν⟩ := hpow.restrictions D₁ W₀ hor hmiddle hd₀ hM hI hsize E' ψ
    hψ ht' hY hdef ha hb hm' hT hc₁ Fₘ.cont hm
  have hχ (g : AG.G) : ψ (diagonalLift hM g) = 1 := DFunLike.congr_fun he g
  have hgen' := Fₘ.overlap C₀ k hM ρ ψ hgen hdeck
  have hβ' := (parameter_gap (Fₘ.split hsetup ht k).src _ _).mpr hβ
  rw [Fₘ.kind] at hβ'
  obtain ⟨_,_,h₁,h₂',h₃⟩ :=
    defining_7_5 (A := Symplectic.coefficients ρ B) (ψ.comp (smallLift hM)) R R' hY hdef hker horth
      Subtype.val_injective hη hf hm continuous_subtypeVal hpr continuous_subtypeVal
      dp RG.dg UG.dg hcentral hM continuous_subtypeVal hc₁ Fₘ.cont D₁ W₀ hd₀ hsize hor hmiddle
      hI hT hK L₁ L₂ E' ψ hψ hν rfl rfl (fun _ _ ↦ rfl) hN hgen' hχ hπ₀ hσ₀ hl hr' hc₁' hc₂'
      hs₁ hs₂ hL hR hmove hw₀ hd hd' (fun g l x ↦ by rw [map_mul]; rfl)
      hinv (fun _ _ _ ↦ rfl) hι hU hB hj hv hdj hdv (fun x ↦ by rw [map_one]; rfl) h₂
      hj' hv' hA hD C₁ (fun _ h ↦ h.1) hw hw' hT₁' hT₂' hP g ch (fun _ h ↦ h) hσ hπ UG.native.separates
      hτ hτ' hr (Fₘ.openGrowth k hsetup ht Λ) AG.native.geometry h hβ'
  exact Fₘ.induces_fixed h₁ h₂' h₃ hcycle

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
