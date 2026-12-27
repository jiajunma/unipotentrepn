import CombUnipotent.Analysis.OpenCellCompactCayleySplit

/-! # Matrix germs in the two open-orbit factors -/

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
open ContinuousLinearMap Cayley
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  (L₀ : N →L[ℝ] (D →L[ℝ] D)) (h₀ : ∀ x, L₀ x ∈ lie (W.smallForm M) W.b)
include hd hI R h₀ in
omit [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] in
theorem right_germ (hB : IsProperMap B) (hk : {h | B h = 1}.Finite) :
    ∃ u : N → H, u 0 = 1 ∧ ContinuousAt u 0 ∧
      HasStrictFDerivAt (B ∘ u) L₀ 0 := by
  have hh := Cayley.curve (W := D) (I := I) (G := H) (T := B) (E := N) (W.smallForm M) W.b hB.isClosedMap hk L₀ h₀
  refine hh ?_
  intro x _ hb hg
  let L := chart (L₀ x)
  let e := LinearEquiv.ofBijective L.toLinearMap hb
  have hs (v w) : W.d (e v) (e w) = W.d v w := by
    rw [← W.small_apply M hd,← W.small_apply M hd]
    exact hg.1 v w
  obtain ⟨t,ht⟩ := hI.full R e hg.2 hs
  exact ⟨t,ContinuousLinearMap.ext ht⟩

variable (L₁ : N →L[ℝ] ((U × D) →L[ℝ] (U × D)))
    (h₁ : ∀ x, L₁ x ∈ lie (W.ambientForm M) W.extra)
    (h₂ : ∀ x v, v ∈ (planeMap Y).range → L₁ x v ∈ (planeMap Y).range)
omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
include hd hI R h₁ h₂ in
theorem left_germ (hT : IsProperMap T) (hk : {g | T g = 1}.Finite) :
    ∃ u : N → P, u 0 = 1 ∧ ContinuousAt u 0 ∧
      HasStrictFDerivAt ((T.comp P.subtype) ∘ u) L₁ 0 := by
  have ht : IsProperMap (T.comp P.subtype) :=
    hT.comp (R.closed hT.continuous).isClosedEmbedding_subtypeVal.isProperMap
  have hk' : {g | T.comp P.subtype g = 1}.Finite := hk.preimage Subtype.val_injective.injOn
  refine curve (T := T.comp P.subtype) (E := N) (W.ambientForm M) W.extra ht.isClosedMap hk' L₁ h₁ ?_
  intro x hx hb hg
  let L := chart (L₁ x)
  let e := LinearEquiv.ofBijective L.toLinearMap hb
  have hs (v w : U × D) :
      W.d (e v).2 (e w).2 - W.u (e v).1 (e w).1 = W.d v.2 w.2 - W.u v.1 w.1 := by
    rw [← W.ambient_apply M hd,← W.ambient_apply M hd]
    exact hg.1 v w
  obtain ⟨t,he⟩ := hI.ambient e hg.2 hs
  have htP : t ∈ P := by
    apply (R.flag t).mpr
    intro u z
    have h : L (plane Y u z) ∈ (planeMap Y).range :=
      Cayley.stable (planeMap Y).range (fun v hv ↦ (planeMap Y).range.smul_mem _ (h₂ x v hv)) hx _
        ⟨(u,z),rfl⟩
    obtain ⟨⟨u',z'⟩,h'⟩ := h
    exact ⟨u',z',(he _).trans h'.symm⟩
  exact ⟨⟨t,htP⟩,ContinuousLinearMap.ext he⟩
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
