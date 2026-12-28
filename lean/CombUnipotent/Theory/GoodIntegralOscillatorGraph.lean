import CombUnipotent.Theory.GoodIntegralOscillatorRelations

/-! # The closed invariant relation representing a possibly degenerate pairing -/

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
  {π : G → X →L[ℂ] X} {σ : G → Y →L[ℂ] Y} {ρ : G → W →L[ℂ] W}
  {C : Pairing W Y} {B : Pairing W X}
  (c : Paired ρ σ C)
  (hc : Continuous fun z : W × X ↦ B z.1 z.2)
  (ha : ∀ g w x, B w (π g x) = B (ρ g⁻¹ w) x)

def graph (B : Pairing W X) (C : Pairing W Y) : Submodule ℂ (X × Y) where
  carrier := {z | ∀ w, C w z.2 = B w z.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w
    simp only [Prod.snd_add,Prod.fst_add,map_add,hx w,hy w]
  smul_mem' := by
    intro a x hx w
    simp only [Prod.smul_snd,Prod.smul_fst,map_smul,hx w]

def domain (B : Pairing W X) (C : Pairing W Y) : Submodule ℂ X :=
  (graph B C).map (LinearMap.fst ℂ X Y)

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] in
theorem mem {x : X} : x ∈ domain B C ↔ ∃ y, ∀ w, C w y = B w x := by
  constructor
  · rintro ⟨⟨z,y⟩,hz,h⟩
    change z = x at h
    exact ⟨y,h ▸ hz⟩
  rintro ⟨y,h⟩
  exact ⟨(x,y),h,rfl⟩

include c hc in
theorem closed : IsClosed (graph B C : Set (X × Y)) := by
  have e : (graph B C : Set (X × Y)) = ⋂ w, {z | C w z.2 = B w z.1} :=
    Set.ext fun z ↦ by rw [Set.mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun w ↦ isClosed_eq
    (c.continuous.comp (continuous_const.prodMk continuous_snd))
    (hc.comp (continuous_const.prodMk continuous_fst))

include c ha in
theorem stable : Stable π σ (graph B C) := by
  intro g x y h w
  change C w (σ g y) = B w (π g x)
  rw [c.adjoint,ha]
  exact h _

include c ha hc in
theorem domain_closed (hp : LeftClosed π σ) : IsClosed (domain B C : Set X) :=
  hp _ (closed c hc) (stable c ha)

end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
