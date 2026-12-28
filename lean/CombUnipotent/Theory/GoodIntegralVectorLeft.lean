import CombUnipotent.Theory.GoodIntegralVectorOperator

/-! # The twisted left action of the first member of the dual pair -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}
  {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : H →* A} {u : V → H}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)
  (hd : CompactJet.Detects D)
  {G K : Type} [Group G] [Group K] {ι : G →* H} {κ : K →* H}
  (Q : Gram.Parabolic ι S.subtype κ) (ρ : G →* (E →L[ℂ] E))

def Preserves (ι : G →* H) (S : Subgroup H) (θ : S → ℂ) : Prop :=
  ∀ g s t, ι g * S.subtype s = S.subtype t * ι g → θ s = θ t

include Q in
omit [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] in
theorem Preserves.shift (h : Preserves ι S θ) (g : G) (s : S) :
    ∃ t : S, ι g⁻¹ * S.subtype s⁻¹ = S.subtype t⁻¹ * ι g⁻¹ ∧ θ s = θ t := by
  obtain ⟨t,ht⟩ := Q.normalize g⁻¹ s⁻¹
  have he := congrArg Inv.inv ht
  simp only [mul_inv_rev,← map_inv,inv_inv] at he
  exact ⟨t⁻¹,by rw [inv_inv]; exact ht,(h g _ _ he.symm).symm⟩

include hu c hc hd Q in
omit [T2Space H] in
theorem left (hp : Preserves ι S θ) :
    ∃ δ : G →* (graph E D S θ →L[ℂ] graph E D S θ),
      ∀ g y w, (δ g w).val [] y = ρ g (w.val [] (ι g⁻¹ * y)) := by
  have one (g : G) : ∃ T : graph E D S θ →L[ℂ] graph E D S θ,
      ∀ w y, (T w).val [] y = ρ g (w.val [] (ι g⁻¹ * y)) := by
    apply operator hd (fun y ↦ (ρ g).comp (read (ι g⁻¹ * y)))
    intro w
    refine full hu c hc hd (f := fun y ↦ ρ g (w.val [] (ι g⁻¹ * y))) ?_ ?_
    · intro l X _ _ x hx hm
      apply regular hu c hc hd w [] (l.comp (ρ g)) X
        (fun z ↦ ι g⁻¹ * x z) (continuous_const.mul hx)
      simp only [Function.comp_def,map_mul]
      exact contDiff_const.mul hm
    · intro s y
      obtain ⟨t,ht,he⟩ := hp.shift Q g s
      change θ s • ρ g (w.val [] (ι g⁻¹ * (S.subtype s⁻¹ * y))) = _
      rw [← mul_assoc,ht,mul_assoc,he,← map_smul,w.prop.1]
  choose T ht using one
  let a : G →* (graph E D S θ →L[ℂ] graph E D S θ) := {
    toFun := T
    map_one' := ContinuousLinearMap.ext fun w ↦ separate _ _ fun y ↦ by
      change (T 1 w).val [] y = w.val [] y
      rw [ht,inv_one,map_one ι,one_mul,map_one ρ]
      rfl
    map_mul' := fun g k ↦ ContinuousLinearMap.ext fun w ↦ separate _ _ fun y ↦ by
      change (T (g*k) w).val [] y = (T g (T k w)).val [] y
      rw [ht,ht,ht,mul_inv_rev,map_mul ι,map_mul ρ,mul_assoc]
      rfl }
  exact ⟨a,fun g y w ↦ ht g w y⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
