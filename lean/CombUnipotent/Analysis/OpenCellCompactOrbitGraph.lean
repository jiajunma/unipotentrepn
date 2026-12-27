import CombUnipotent.Analysis.OpenCellCompactOrbitConstruction

/-! # The stabilizer of the diagonal isotropic space in (7.9) -/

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

def plane (Y : Gram.Witt Q A B Z) (u : U) (z : Z) : U × D := (u,Y.j u + Y.l z)

/-- The ambient parabolic is defined by preservation of the isotropic
space from (7.9). No orbit or stabilizer equality with the subgroup
is part of these hypotheses. -/
structure Diagonal (Y : Gram.Witt Q A B Z) (P : Subgroup J)
    (T : J →* ((U × D) →L[ℝ] (U × D))) (a : G →* J) (b : H →* J) : Prop where
  left : ∀ g u v, T (a g) (u,v) = (A g u,v)
  right : ∀ h u v, T (b h) (u,v) = (u,B h v)
  flag : ∀ t, t ∈ P ↔ ∀ u z, ∃ u' z', T t (plane Y u z) = plane Y u' z'
  commute : ∀ g h, Commute (a g) (b h)

namespace Diagonal
variable (R : Diagonal Y P T a b)
include R

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem diagonal_matrix (g : G) (u : U) (z : Z) :
    T (a g * b (m g)) (plane Y u z) = plane Y (A g u) z := by
  simp only [plane,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,
    R.left,R.right,map_add,Y.middle,Y.split _ _ (Y.orth z)]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem diagonal (g : G) : a g * b (m g) ∈ P :=
  (R.flag _).mpr (fun u z ↦ ⟨_,_,R.diagonal_matrix g u z⟩)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem small (s : S) : b (η s) ∈ P := by
  apply (R.flag _).mpr
  intro u z
  obtain ⟨w,h⟩ := Y.translate s u
  obtain ⟨v,hv⟩ := Y.invariant s z
  exact ⟨u,w+v,by simp only [plane,R.right,map_add,h,hv,add_assoc]⟩

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem stable {h : H} (hh : b h ∈ P) (u : U) (z : Z) :
    ∃ w, B h (Y.j u + Y.l z) = Y.j u + Y.l w := by
  obtain ⟨u',w,e⟩ := (R.flag _).mp hh u z
  simp only [plane,R.right,Prod.mk.injEq] at e
  exact ⟨w,e.1.symm ▸ e.2⟩

/- The only lifting condition is that a middle element acting trivially in
the defining representation has a representative in the small factor. -/
omit [FiniteDimensional ℝ Z] in
theorem stabilizer (C : Stabilizers Y i₁ j₁)
    (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s) (h : H) :
    b h ∈ P ↔ ∃ s, h = η s := by
  refine ⟨fun hh ↦ ?_,by rintro ⟨s,rfl⟩; exact R.small s⟩
  have hp : h ∈ Q.P := C.flag h (fun z ↦ by simpa using R.stable hh 0 z)
  obtain ⟨g,r,hr,n,hn,e⟩ := Q.levi h hp
  obtain ⟨s,hs⟩ := (Q.subgroup _).mpr ⟨r,hr,n,hn,rfl⟩
  rw [mul_assoc,hs] at e
  have ha (u) : A g u = u := by
    obtain ⟨w,hw⟩ := R.stable hh u 0
    simp only [map_zero,add_zero] at hw
    rw [← Y.blocks.compress g s,← e]
    change ContinuousLinearMap.adjoint Y.j.toContinuousLinearMap (B h (Y.j u)) = u
    rw [hw,map_add,Gram.left_inverse,Gram.adjoint_zero Y.j (Y.orth w),add_zero]
  obtain ⟨t,ht⟩ := hk g ha
  exact ⟨t*s,by rw [map_mul,e,ht]⟩

end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
