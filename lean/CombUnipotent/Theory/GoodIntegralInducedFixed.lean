import CombUnipotent.Theory.GoodIntegralInducedDerivative

/-! # The generators preserve the parabolic equivariance equations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.InductionStep GoodOscillator
open Filter Topology
open scoped Classical

namespace Directional

variable {S : ClassicalGroup}
  {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W]
  {G : Type} [Group G]

variable [T2Space W] (δ : G →* (W →L[ℂ] W)) (π : S.G →* (W →L[ℂ] W))
  (h : ∀ g k w, δ k (π g w) = π g (δ k w))

theorem weak_fixed (a : WeakAction (S := S) π) :
    WeakAction (S := S) (right δ π h) := by
  have := SectionTen.Moment.separating (X := W)
  refine ⟨fun x ↦ ?_,fun d hd ↦ ?_⟩
  · exact (a.orbit x.val).subtype_mk fun g ↦ (right δ π h g x).prop
  obtain ⟨Z,hZ⟩ := a.along d hd
  have hz (x : fixed δ) : Z x.val ∈ fixed δ := by
    intro k
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have h₁ : HasDerivAt (fun t ↦ L (π (d t) x.val)) (L (δ k (Z x.val))) 0 := by
      simpa only [ContinuousLinearMap.comp_apply,h,x.prop k] using hZ x.val (L.comp (δ k))
    exact h₁.unique (hZ x.val L)
  let D := (Z.comp (fixed δ).subtypeL).codRestrict (fixed δ) hz
  refine ⟨D,fun x L ↦ ?_⟩
  obtain ⟨f,hf⟩ := StrongDual.exists_extension (fixed δ) L
  have he (g : S.G) : f (π g x.val) = L (right δ π h g x) := hf (right δ π h g x)
  have e : f (Z x.val) = L (D x) := hf (D x)
  simpa only [he,e] using hZ x.val f

variable {E F : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} [FirstCountableTopology W] [CompleteSpace W]
  (M : Induction.Model S.G S.G F W χ ρ)

theorem VectorDerivatives.target (a : VectorDerivatives M)
    (hc : ∀ w, Continuous (fun g ↦ M.R g w)) : WeakAction (S := S) M.target :=
  weak_fixed _ _ M.commuting (a.action M hc)

end Directional
end BMSZ.Theory.GoodIntegral
