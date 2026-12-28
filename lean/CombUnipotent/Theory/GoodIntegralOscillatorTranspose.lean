import CombUnipotent.Theory.GoodIntegralOscillatorCompactTranspose

/-! # A continuous equivariant transpose via closed images and finite compact averages -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Filter Topology

namespace Relation

variable {G X Y W : Type*} [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : G →* (X →L[ℂ] X)} {σ : G → Y →L[ℂ] Y} {ρ : G → W →L[ℂ] W}
  {C : Pairing W Y} {B : Pairing W X}
  (c : Paired ρ σ C)
  (hc : Continuous fun z : W × X ↦ B z.1 z.2)
  (ha : ∀ g w x, B w (π g x) = B (ρ g⁻¹ w) x)

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}

variable [IsTopologicalAddGroup X] [FirstCountableTopology X] [ContinuousSMul ℂ X]
  [BaireSpace X]
  [IsTopologicalAddGroup Y] [FirstCountableTopology Y] [ContinuousSMul ℂ Y]
  (hy : @CompleteSpace Y (IsTopologicalAddGroup.rightUniformSpace _))

include c hc ha hy

theorem continuous_map (h : ∀ x, ∃ y, ∀ w, C w y = B w x) :
    ∃ p : X →L[ℂ] Y, (∀ w x, C w (p x) = B w x) ∧
      ∀ g x, p (π g x) = σ g (p x) := by
  choose p hp using h
  let q : X →ₗ[ℂ] Y :=
    { toFun := p
      map_add' := by
        intro x y
        apply c.ext
        intro w
        simp only [map_add,hp]
      map_smul' := by
        intro a x
        change p _ = a • p x
        apply c.ext
        intro w
        simp only [map_smul,hp] }
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have he : Continuous q := by
    apply continuous_of_graph q
    intro x y z hx hz
    have he := (closed c hc).mem_of_tendsto (hx.prodMk_nhds hz)
      (Filter.Eventually.of_forall fun n ↦ show (z n,q (z n)) ∈ graph B C from hp _)
    exact c.ext fun w ↦ (hp x w).trans (he w).symm
  refine ⟨⟨q,he⟩,fun w x ↦ hp x w,fun g x ↦ ?_⟩
  apply c.ext
  intro w
  change C w (p _) = C w (σ g (p x))
  rw [c.adjoint,hp,hp,ha]

variable [PolynormableSpace ℂ X] [T2Space X] [CompactSpace K] [BorelSpace K]
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem transpose (hp : LeftClosed (fun g ↦ π g) σ)
    (hs : Smoothing dk (tests K) (fun k w ↦ ρ (i k) w) C.flip)
    (hx : Accepts dk i π {κ | Continuous κ})
    (ht : ∀ x, Continuous fun k ↦ π (i k) x)
    (hsep : (Kernels.algebra (K := K)).SeparatesPoints) :
    ∃ p : X →L[ℂ] Y, (∀ w x, C w (p x) = B w x) ∧
      ∀ g x, p (π g x) = σ g (p x) :=
  continuous_map c hc ha hy (all c hc ha hs hx hp ht hsep)

end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
