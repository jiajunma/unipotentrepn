import CombUnipotent.Theory.GoodIntegralVectorElementary

/-! # The compact picture separates the fixed vector sections -/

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
  [TopologicalSpace K] {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] (v : F →L[ℂ] H → ℂ)

attribute [local instance] uniform

include Q in
omit [T2Space H] [SecondCountableTopology H] [FirstCountableTopology E]
  [CompleteSpace E] [IsTopologicalGroup H] in
theorem picture (hκ : Continuous κ) (M : Induction.Model H H F (graph E D S θ) 1 ρ)
    (he : ∀ y w, M.fib.ev y w = w.val [] y)
    (ha : ∀ g y, M.a g y = ι g⁻¹ * y) :
    ∃ P : Picture M K, ∀ k, P.base k = κ k := by
  have ev : Continuous fun z : graph E D S θ × K ↦ M.fib.ev (κ z.2) z.1 := by
    simp only [he]
    have ht : Continuous fun z : graph E D S θ × K ↦ z.1.val [] :=
      (continuous_apply []).comp (continuous_subtypeVal.comp continuous_fst)
    exact ht.eval (hκ.comp continuous_snd)
  have detect (w : fixed M.δ) (hw : ∀ k, M.fib.ev (κ k) w.val = 0) : w = 0 := by
    apply Subtype.ext
    apply separate
    intro y
    obtain ⟨g,k,t,rfl⟩ := Q.factor y
    let y' := ι g⁻¹ * κ k
    have hz : ρ g (w.val.val [] y') = 0 := by
      have hx := M.fib.action g (κ k) w.val
      rw [w.prop g,hw,ha,he] at hx
      simpa only [MonoidHom.one_apply,one_smul] using hx.symm
    have hz' : w.val.val [] y' = 0 := by
      have hx : (ρ g⁻¹ * ρ g) (w.val.val [] y') = 0 := by
        change ρ g⁻¹ (ρ g (w.val.val [] y')) = _
        rw [hz,map_zero]
      rw [← map_mul,inv_mul_cancel,map_one] at hx
      exact hx
    have hs := w.val.prop.1 t (S.subtype t * y')
    rw [map_inv,inv_mul_cancel_left,hz',smul_zero] at hs
    exact hs.symm
  exact ⟨⟨κ,ev,detect⟩,fun _ ↦ rfl⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
