import CombUnipotent.Analysis.OpenCellCompactNaturalUnique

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
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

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
  {l₁ : F' →L[ℂ] C(RG.native.K,ℂ)} {l₂ : V' →L[ℂ] C(RG.native.K,ℂ)}

variable {P₁ : Set (ℝ → AG.native.K)}
open scoped InnerProductSpace
variable [FirstCountableTopology U]
  {I J₀ I₀ X₀ Y₀ T : Type*}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → UG.G}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : UG.G → Y₀} {C C'₁ : Bundle pr I V₀}
  {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

variable {π₀ : RG.G →* (F' →L[ℂ] F')} {σ₀ : RG.G →* (V' →L[ℂ] V')}
  {f : F' → UG.G → ℂ} {f' : V' → UG.G → ℂ}

/-- The open-orbit output of Theorem 7.5 before the wavefront calculation. -/
def IntegralData (ρ : AG.G →* (E →L[ℂ] E)) (B : Pairing E U)
    (L : Sections RG) (Y : Sections UG) : Prop :=
  ∃ (hL : L.Dual) (_hY : Y.Dual),
    letI := hL.add
    letI := hL.mod
    letI := hL.top
    Presents AG.dg (Symplectic.coefficients ρ B) hL.Q (L.τ ∘ Fₘ.j) (L.τ ∘ Fₘ.ι) Y.τ

section

variable
    (k : Cases s xs) (hsetup : Setup s xs q)
    (ht : t ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (u : Fₘ.Coordinates k)
    {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
    (ψ : u.frame.native.large →* ℂ) (hψ : Continuous ψ)
    (R : TargetSections K u.frame.native.Y ds (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀ Z₁)
    (R' : TargetSections L u.frame.native.Y ds (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)) r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hpr : Continuous pr)
    (L₁ : Values u.frame.native.large RG.native.K.subtype Fₘ.ι l₁ f)
    (L₂ : Values u.frame.native.large RG.native.K.subtype Fₘ.ι l₂ f')
    (hpow : u.frame.native.forms.CharacterPower u.frame.native.space (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
      u.frame.native.diagonal u.frame.native.paper ψ s)
    (hgen : InductionStep.Genuine AG.native.defining ρ)
    (hdeck : s = .B → ∀ t : u.frame.native.large, RG.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1)
    (hπ₀ : ∀ g x t, L₁.value (π₀ g x) t = L₁.value x (t*g))
    (hσ₀ : ∀ g x t, L₂.value (σ₀ g x) t = L₂.value x (t*g))
    (hl : Function.Injective L₁.value) (hr' : Function.Injective L₂.value)
    (hc₁' : ∀ t : u.frame.native.large, L₁.scalar t =
      (u.frame.native.char ψ) t)
    (hc₂' : ∀ t : u.frame.native.large, L₂.scalar t =
      (u.frame.native.char (reciprocal ψ)) t)
    (hs₁ : FullScalar l₁ (u.frame.native.large.comap RG.native.K.subtype)
      (Extension.restriction RG.native.K.subtype
        (u.frame.native.char ψ))
      (Extension.smooth {d | Direction d}))
    (hs₂ : FullScalar l₂ (u.frame.native.large.comap RG.native.K.subtype)
      (Extension.restriction RG.native.K.subtype
        (u.frame.native.char (reciprocal ψ)))
      (Extension.smooth {d | Direction d}))
    (hL : ∀ x, Continuous fun k ↦ π₀ (RG.native.K.subtype k) x)
    (hR : ∀ y, Continuous fun k ↦ σ₀ (RG.native.K.subtype k) y)
    (hd : M.PureContinuous) (hd' : N.PureContinuous)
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
    (h : QuotientDual.Bounded AG.native.geometry AG.sig.kind.mult β AG.native.profile ρ B)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < β)

include k hsetup ht u ψ hψ R R' hpr L₁ L₂ hpow hgen hdeck hπ₀ hσ₀ hl hr'
  hc₁' hc₂' hs₁ hs₂ hL hR hd hd' hinv hU hB hj hv hdj hdv hj' hA hD hw hw'
  hT₁ hT₂ hP hσ hπ hτ hτ' hr h hβ

set_option maxHeartbeats 4000000 in
/-- The native integral presentation uses no statement about its target cycle. -/
theorem native_7_5_integral :
    Fₘ.IntegralData ρ B ⟨F',π₀⟩ (Sections.induced UG M.δ M.target) := by
  let C₀ := u.C₀
  let C₂ := u.C₂
  let C₃ := u.C₃
  let d := u.frame
  let p := d.native
  let m := d.embedding
  let D₁ := p.forms
  let W₀ := p.space
  have hd₀ := p.form
  have a := p.splitCoordinates
  have hP₀' := p.large_iff
  have hflag := p.hflag
  have hcentral := p.central
  have hz := p.flag_rank hsetup ht
  have hN := p.radical
  let E' := p.paper
  have hsign := p.quaternionic
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  have hf := p.small_ker
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set UG.G))
  let dp : Measure p.large := Measure.haar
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
  have hT₁' : R.Differential (SplitCoordinates.directions (A := AG) (U := UG) m p.W.small.subtype) := by
    intro i
    obtain ⟨n,h⟩ := hT₁ i
    exact ⟨n,a.operators W₀ hM hd₀ hY hsize hcentral (ρ := M.L) hσ h⟩
  have hT₂' : R'.Differential (SplitCoordinates.directions (A := AG) (U := UG) m p.W.small.subtype) := by
    intro i
    obtain ⟨n,h⟩ := hT₂ i
    exact ⟨n,a.operators W₀ hM hd₀ hY hsize hcentral (ρ := N.L) hπ h⟩
  let W₁ := p.view hψ L₁ hc₁' hπ₀ l₂
  obtain ⟨hmax,hn⟩ := NativePlane.full_rank hsetup ht Fₘ k
  have hwal := p.wallach hmax hn hpow hψ
  let Λ := p.ambientBound hψ L₁ hc₁' hπ₀ l₂ hc₁ hwal
  have hmove (g : AG.G) (z : RG.native.K) :
      RG.native.K.subtype z * Fₘ.j g * (RG.native.K.subtype ((W₁.action g).move z))⁻¹ ∈ p.large :=
    p.shift.relation (Fₘ.j g) z
  have hw₀ (g : AG.G) (z : RG.native.K) : W₁.ρ g z =
      L₁.scalar (RG.native.K.subtype z * Fₘ.j g * (RG.native.K.subtype ((W₁.action g).move z))⁻¹) :=
    (hc₁' (p.shift.factor (Fₘ.j g) z)).symm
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
  obtain ⟨ha,hb,hm'⟩ := Fₘ.embeddings C₀ C₂ k hM (fun _ ↦ d.injective)
  obtain ⟨he,_,hν⟩ := hpow.restrictions D₁ W₀ hor hmiddle hd₀ hM hI hsize E' ψ
    hψ ht' hY hdef ha hb hm' hT hc₁ Fₘ.cont hm
  have hχ (g : AG.G) : ψ (diagonalLift hM g) = 1 := DFunLike.congr_fun he g
  have hgen' := Fₘ.overlap C₀ k hM ρ ψ hgen
    (fun he t h₀ ↦ hdeck he t ((C₃.kernel _).mp h₀))
  have hβ' := (parameter_gap (Fₘ.split hsetup ht k).src _ _).mpr hβ
  rw [Fₘ.kind] at hβ'
  obtain ⟨_,_,h₁,h₂',h₃⟩ :=
    defining_7_5 (W₁ := W₁) (A := Symplectic.coefficients ρ B) (ψ.comp (smallLift hM)) R R' hY hdef hker horth
      Subtype.val_injective hη hf hm continuous_subtypeVal hpr continuous_subtypeVal
      dp RG.dg UG.dg hcentral hM continuous_subtypeVal hc₁ Fₘ.cont D₁ W₀ hd₀ hsize hor hmiddle
      hI hT hK L₁ L₂ E' ψ hψ hν rfl rfl (fun _ _ ↦ rfl) hN hgen' hχ hπ₀ hσ₀ hl hr' hc₁' hc₂'
      hs₁ hs₂ hL hR hmove hw₀ hd hd' (fun g l x ↦ by rw [map_mul]; rfl)
      hinv (fun _ _ _ ↦ rfl) hι hU hB hj hv hdj hdv (fun x ↦ by rw [map_one]; rfl) h₂
      hj' hv' hA hD C₁ (fun _ h ↦ h.1) hw hw' hT₁' hT₂' hP g ch (fun _ h ↦ h) hσ hπ UG.native.separates
      hτ hτ' hr (Fₘ.openGrowth k hsetup ht Λ) AG.native.geometry h hβ'
  obtain ⟨c,hc,C,_,hC⟩ := h₃
  exact ⟨⟨_,_,_,h₁⟩,⟨_,_,_,hC.unscale hc⟩,h₂'⟩

set_option maxHeartbeats 4000000 in
/-- Native version of Theorem 7.5 for Theorem 10.2. A null flag and a
middle summand in the defining coordinates determine both parabolics,
the underlying complex plane, and the subgroup for the target sections.
The scalar character on the middle group is trivial. The target character
is exactly the small restriction of the inducing character. -/
theorem native_7_5
    (hcycle : Fₘ.W.has M.target (InducedWeak s xs q t)) :
    Fₘ.SectionInduction ρ B t ⟨F',π₀⟩ (Sections.induced UG M.δ M.target) := by
  obtain ⟨hL₀,hY,hp⟩ := Fₘ.native_7_5_integral k hsetup ht u ψ hψ R R' hpr L₁ L₂
    hpow hgen hdeck hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hL hR hd hd' hinv hU
    hB hj hv hdj hdv hj' hA hD hw hw' hT₁ hT₂ hP hσ hπ hτ hτ' hr h hβ
  exact ⟨hL₀,hY,hp,hcycle⟩

end

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
