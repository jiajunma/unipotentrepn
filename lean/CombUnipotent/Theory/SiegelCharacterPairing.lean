import CombUnipotent.Theory.SiegelCharacterJacobian

/-! # The compact bilinear integral on the registered scalar realizations -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L) (B' : ScalarSection u (reciprocal ψ) L')

theorem compact_translate {g : R.G} {r b : R.native.K} {t : u.frame.native.large}
    (h : R.native.K.subtype r * g = t.val * R.native.K.subtype b) (x : L.X) :
    B.compact (L.τ g x) r = u.frame.native.char ψ t * B.compact x b := by
  rw [← B.translate _ r]
  change B.compact ((L.τ (R.native.K.subtype r) * L.τ g) x) 1 = _
  rw [← map_mul,h,B.formula]

theorem pairing_invariant (hψ : Continuous ψ) (g : R.G) (x : L.X) (y : L'.X) :
    (∫ a, B.compact (L.τ g x) a * B'.compact (L'.τ g y) a ∂R.dk) =
      ∫ a, B.compact x a * B'.compact y a ∂R.dk := by
  obtain ⟨b,t,hb⟩ := jacobian u.frame.native hψ g
  have h := Cutoff.pairing_invariant b _ _ (fun a ↦ (hb a).2)
    (B.compact x).continuous.measurable (B'.compact y).continuous.measurable
  refine Eq.trans ?_ h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a ↦ congrArg₂ (· * ·)
    (compact_translate B (hb a).1 x) (compact_translate B' (hb a).1 y)

theorem adjoint (hψ : Continuous ψ) (g : R.G) (x : L.X) (y : L'.X) :
    (∫ a, B.compact (L.τ g x) a * B'.compact y a ∂R.dk) =
      ∫ a, B.compact x a * B'.compact (L'.τ g⁻¹ y) a ∂R.dk := by
  have h : L'.τ g (L'.τ g⁻¹ y) = y := by
    change (L'.τ g * L'.τ g⁻¹) y = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  simpa only [h] using pairing_invariant B B' hψ g x (L'.τ g⁻¹ y)

theorem constant_smooth {K : Type} [Group K] [TopologicalSpace K]
    (Z : Set (ℝ → K)) (c : ℂ) : ContinuousMap.const K c ∈ Extension.smooth Z := by
  intro n
  induction n generalizing c with
  | zero => exact continuous_const
  | succ n ih =>
    rw [Extension.order]
    exact ⟨continuous_const,fun _ _ ↦ ⟨_,ih 0,fun _ ↦ hasDerivAt_const _ _⟩⟩


theorem compact_constant (hψ : Continuous ψ)
    (hr : ∀ t, u.frame.native.char ψ t = (‖u.frame.native.char ψ t‖ : ℂ)) (c : ℂ) :
    ∃ x, ∀ a, B.compact x a = c := by
  let f := ContinuousMap.const R.native.K c
  have hf : f ∈ Set.range B.compact := by
    refine (B.full f).mpr ⟨constant_smooth _ c,fun b a ↦ ?_⟩
    have h := Extension.on_compact u.frame.native.closed_large continuous_subtypeVal
      (u.frame.native.char_cont hψ) b
    have he : Extension.restriction R.native.K.subtype (u.frame.native.char ψ) b = 1 :=
      (hr _).trans ((congrArg Complex.ofReal h).trans Complex.ofReal_one)
    rw [he,one_mul]
    rfl
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,fun a ↦ DFunLike.congr_fun hx a⟩

theorem fixed_constant (hψ : u.frame.native.char ψ = 1)
    (x : L.X) (c : ℂ) (hx : ∀ a, B.compact x a = c) (g : R.G) : L.τ g x = x := by
  apply B.inj
  apply ContinuousMap.ext
  intro r
  obtain ⟨t,b,h⟩ := u.frame.native.decompose (R.native.K.subtype r * g)
  rw [compact_translate B h,hψ,hx,hx,MonoidHom.one_apply,one_mul]

end BMSZ.Theory.SiegelCharacter
