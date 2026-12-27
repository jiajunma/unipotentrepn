import CombUnipotent.Analysis.OpenCellCompactRadicalTorus

/-! # Lifting dilations into the small subgroup -/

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
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
variable (R : Diagonal Y P T a b)
variable (C : Stabilizers Y i₁ j₁) (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
  (hf : W.Full)

include R C hk hf hd hs in
theorem torus_lift {t : ℝ} (ht : t ≠ 0) :
    ∃ s : S, (∀ u, B (η s) (Y.j u) = Y.j u) ∧
      (∀ z, B (η s) (Y.l z) = t • Y.l z) ∧
      (∀ z, B (η s) (M.dual (firstTwo_injective Y) z) =
        t⁻¹ • M.dual (firstTwo_injective Y) z) := by
  obtain ⟨r,hr⟩ := hf (W.torus M hd hs ht) (W.torus_ops M hd hs ht) (W.torus_preserve M hd hs ht)
  have he x := (hr _).trans (W.torus_apply M hd hs ht x)
  have h₁ (u) : B r (Y.j u) = Y.j u := by
    simpa only [W.frame_apply,map_zero,add_zero,smul_zero] using he ((u,0),0)
  have h₂ (z) : B r (Y.l z) = t • Y.l z := by
    simpa only [W.frame_apply,map_zero,zero_add,add_zero,map_smul,smul_zero] using he ((0,z),0)
  have h₃ (z) : B r (M.dual (firstTwo_injective Y) z) =
      t⁻¹ • M.dual (firstTwo_injective Y) z := by
    simpa only [W.frame_apply,map_zero,zero_add,map_smul,smul_zero] using he ((0,0),z)
  have h : b r ∈ P := by
    apply (R.flag _).mpr
    intro u z
    exact ⟨u,t • z,by rw [plane,plane,R.right,map_add,h₁,h₂,map_smul]⟩
  obtain ⟨s,rfl⟩ := (R.stabilizer C hk r).mp h
  exact ⟨s,h₁,h₂,h₃⟩

include R hd hs in
theorem opposite_translate {n : H} (hn : n ∈ Q.N) (z : Z) :
    ∃ u y, B n (M.dual (firstTwo_injective Y) z) =
       Y.j u + Y.l y + M.dual (firstTwo_injective Y) z := by
  obtain ⟨x,hx⟩ := (W.targetFrame M hd hs).surjective (B n (M.dual (firstTwo_injective Y) z))
  have he : x.2 = z := by
    apply ext_inner_right ℝ
    intro y
    have hz (w : Z) : W.d (Y.l y) (M.dual (firstTwo_injective Y) w) = ⟪w,y⟫_ℝ := by
      have hh := M.dual_pair (firstTwo_injective Y) (W.firstTwo_radical M hd) (0,y) w
      rw [← hd,firstTwo_apply,map_zero,zero_add] at hh
      exact hh
    have hp := W.preserve (b n) (0,Y.l y) (0,M.dual (firstTwo_injective Y) z)
    rw [R.right,R.right,Y.radical _ hn] at hp
    dsimp only at hp
    have hp' := sub_left_inj.mp hp
    rw [hz,← hx,hd,W.frame_apply,M.add_right,← hd _ (M.dual _ _),hz] at hp'
    have hh := W.firstTwo_radical M hd y x.1
    rw [firstTwo_apply,firstTwo_apply,map_zero,zero_add] at hh
    rw [hh,zero_add] at hp'
    exact hp'
  refine ⟨x.1.1,x.1.2,?_⟩
  rw [← hx,W.frame_apply,he]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
