import CombUnipotent.Theory.GoodIntegralVectorPicture

/-! # The induction model from the quotient and the vector graph -/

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

include hu c hc hd Q in
omit [T2Space H] in
theorem model (hκ : Continuous κ) (hp : Preserves ι S θ) (h : ScalarValues θ v)
    (L : H →* (F →L[ℂ] F)) (hL : ∀ g f y, v (L g f) y = v f (y*g)) :
    ∃ (M : Induction.Model H H F (graph E D S θ) 1 ρ) (P : Picture M K),
      M.value = v ∧ (∀ y w, M.fib.ev y w = w.val [] y) ∧
      (∀ g y, M.a g y = ι g⁻¹ * y) ∧ (∀ g y, M.b g y = y*g) ∧
      (∀ k, P.base k = κ k) := by
  obtain ⟨R,hR⟩ := right (θ := θ) (E := E) hu c hc hd
  obtain ⟨δ,hδ⟩ := left hu c hc hd Q ρ hp
  obtain ⟨T,hT⟩ := elementary (E := E) hu c hc hd v h
  let M : Induction.Model H H F (graph E D S θ) 1 ρ := {
    a := fun g y ↦ ι g⁻¹ * y
    b := fun g y ↦ y*g
    commute := fun _ _ _ ↦ (mul_assoc _ _ _).symm
    δ := δ
    R := R
    L := L
    fib := {
      ev := read
      separate := fun x y he ↦ separate x y he
      action := fun g y w ↦ by
        simp only [MonoidHom.one_apply,one_smul]
        exact hδ g y w }
    value := v
    rightW := fun g y w ↦ hR g w y
    rightF := fun g y f ↦ hL g f y
    elementary := T
    pure := hT }
  obtain ⟨P,hP⟩ := picture Q ρ hκ M (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨M,P,rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl,hP⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
