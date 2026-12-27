import CombUnipotent.Analysis.OpenCellCompactTenCharacter

/-! # Restriction of the natural characters to both factors in (7.12)-(7.13) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
variable {K : Type*} [Group K] {i : K →* J}
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley OneParam
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)
variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace J] [SecondCountableTopology J]
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

open RootDensity

universe v

/-- Defining-type information in the cases of Lemma 7.9. -/
def DiagonalType (s : Kind) : Prop :=
  match s with
  | .B | .D => ∃ (V₁ : Type v) (_ : AddCommGroup V₁) (_ : Module ℂ V₁)
        (C : ClassicalSpace V₁) (e : V₁ ≃ₗ[ℝ] U) (π : G →* C.realGroup),
      C.ε = -1 ∧ C.d = -1 ∧ Function.Surjective π ∧ ∀ g x, A g (e x) = e ((π g).val x)
  | .C | .M => True
  | .Cstar | .Dstar => E.s = -1 ∧ Function.Injective T

include S R E hR hd hI hs in
omit [T2Space H] [IsTopologicalGroup H] [T2Space J] in
theorem CharacterPower.restrictions {s : Kind}
    (hψ : Continuous ψ) (hc : W.CharacterPower M hj R E ψ s)
    (ht : W.DiagonalType M hj E s) (hY : Stabilizers Y i₁ j₁) (h : DefiningType A T)
    (ha : Function.Injective a) (hb : Function.Injective b) (hm : Function.Injective m)
    (hT : Continuous T) (ha' : Continuous a) (hb' : Continuous b) (hm' : Continuous m) :
    ψ.comp (diagonalLift R) = 1 ∧
      (∀ t, ‖(ψ.comp (smallLift R)) t‖ =
        |(Gram.restriction Y.l (B (η t))).det| ^ (parameter s / 2)) ∧
      W.HasExponent M hj R E ψ (parameter s) := by
  refine ⟨?_,hc.small W M hj R E ψ,hc.exponent W M hj R E ψ⟩
  apply MonoidHom.ext
  intro g
  change ψ (diagonalLift R g) = 1
  cases s
  case B | D =>
    obtain ⟨V₁,_,_,C,e,π,hε,hd₁,hπ,hA⟩ := ht
    exact W.diagonal_symplectic M hR hj hd R hI hs E ψ hY h ha hb hm hT ha' hb' hm'
      hψ C hε hd₁ e π hπ hA g
  case C | M => exact hc _
  case Cstar | Dstar =>
    obtain ⟨hs',hf⟩ := ht
    have hp := W.proper_ambient M hj hd hI hT h.finite.isCompact
    apply Siegel.Quaternionic.trivial E hs' (W.siegel M hR hj hd hs R hI hp) ψ _
      (diagonalLift R g) (W.origin_det M hR hj hd hs R hI hp g)
    intro p hp'
    have h₁ := W.origin_kernel M hR hj hd hs R hI hp p hp'
    rw [show p = 1 from Subtype.ext (hf (h₁.trans (map_one T).symm)),map_one]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
