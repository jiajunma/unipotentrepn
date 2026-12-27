import CombUnipotent.Analysis.OpenCellCompactJetVertical

/-! # Compact, middle and stabilizer axes for an induced representation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Derivative
open Induction Induction.Packing Kernel
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀]
  {Z : Type} [TopologicalSpace H] [TopologicalSpace S] [MeasurableSpace S]
  [FiniteDimensional ℝ D] {ds : Measure S} {θ : S → ℂ}
  {X Y₀ I : Type*} [TopologicalSpace X] [TopologicalSpace Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Group X]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]
  {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
variable [TopologicalSpace G] {P₀ : Set (ℝ → X)} {P₁ : Set (ℝ → H)} {P₂ : Set (ℝ → G)}


/-- Coordinate data shared by the two inducing spaces. All conditions concern
the three groups, with no seminorms or infinitesimal representation identities. -/
structure Frame (ι : G →* H) (η : S →* H) (κ : X →* H)
    (P₀ : Set (ℝ → X)) (P₁ : Set (ℝ → H)) (P₂ : Set (ℝ → G)) : Prop where
  zero : ∀ d ∈ P₀, d 0 = 1
  conjugate : Derivative.Coordinates κ P₀ P₁
  compact : Derivative.Coordinates (MonoidHom.id X) P₀ P₀
  split : ∀ d ∈ P₁, (∃ p ∈ P₀, d = κ ∘ p) ∨
    (∃ p ∈ P₂, Direction p ∧ d = ι ∘ p) ∨ (∃ p, d = η ∘ p)

namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)
include R

omit [TopologicalSpace G] in
theorem identity (h) (w : fixed M.δ) :
    K.ev 1 (M.target h w) = M.fib.ev h w.val := by
  change M.fib.ev (K.base 1) (M.R h w.val) = _
  rw [M.rightW,R.right,R.base,map_one,one_mul]

omit [TopologicalSpace G] in
theorem middle (g : G) (h : H) (w : fixed M.δ) :
    M.fib.ev (ι g*h) w.val = χ g • ρ g (M.fib.ev h w.val) := by
  rw [← w.property g,M.fib.action,R.left,map_inv,inv_mul_cancel_left]
  conv_rhs => rw [w.property g]
  rfl

omit [TopologicalSpace G] in
theorem stabilizer (s : S) (h : H) (w : fixed M.δ) :
    M.fib.ev (η s*h) w.val = θ s • M.fib.ev h w.val := by
  simpa only [map_inv,inv_mul_cancel_left] using (R.equivariance w s (η s*h)).symm

variable [T2Space E] [IsUniformAddGroup E] [CompleteSpace E] [FirstCountableTopology E]

theorem vertical (C : Frame ι η κ P₀ P₁ P₂) (hχ : ∀ g, χ g * χ g = 1)
    (hw : WeakOn ρ P₂) (T) (h : T ∈ generators M.target P₁) :
    T ∈ generators (M.target.comp κ) P₀ ∨ Vertical (K.ev 1) T := by
  obtain ⟨d,hd,hT⟩ := h
  rcases C.split d hd with ⟨p,hp,rfl⟩ | ⟨p,hp,hs,rfl⟩ | ⟨p,rfl⟩
  · exact .inl ⟨p,hp,hT⟩
  · right
    apply hT.vertical (hw p hp)
    intro t w
    have he : χ (p t) = 1 := by
      conv_lhs => rw [← add_halves t,hs.add,map_mul]
      exact hχ _
    rw [R.identity]
    simp only [Function.comp_apply,Picture.ev,ContinuousLinearMap.comp_apply,
      R.base,map_one]
    simpa only [mul_one,he,one_smul] using! R.middle (p t) 1 w
  · right
    apply hT.character (c := θ ∘ p)
    intro t w
    rw [R.identity]
    simpa only [Function.comp_apply,Picture.ev,ContinuousLinearMap.comp_apply,
      R.base,map_one,mul_one] using! R.stabilizer (p t) 1 w

end MatrixData

end Compact
end BMSZ.Analysis.OpenCell
