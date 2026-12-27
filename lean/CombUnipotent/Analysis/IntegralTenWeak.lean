import CombUnipotent.Analysis.IntegralEquality
import CombUnipotent.Analysis.IntegralGradedProduct
import CombUnipotent.Analysis.StarCompactThird

/-! # Weak cycles on the bounded representations of a fixed target -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u

/-- Partial relation for the weak associated cycle at one fixed orbit.
Taking sums or quotients is only asserted on its domain. -/
structure WeakAC (D : Type*) where
  has : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X],
    (D → X →L[ℂ] X) → SYD.Cycle → Prop
  equiv : ∀ {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
      {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y} {a b},
    has t a → has r b → ∀ e : X ≃L[ℂ] Y, (∀ k x, e (t k x) = r k (e x)) → a = b
  sum : ∀ {I : Type} [Fintype I] {X : I → Type u}
      [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, TopologicalSpace (X i)]
      {t : ∀ i, D → X i →L[ℂ] X i} {a : I → SYD.Cycle},
    (∀ i, has (t i) (a i)) → has (piAct t) (∑ i, a i)
  quotient : ∀ {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
      {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y} {a b},
    has t a → has r b → ∀ d : X →L[ℂ] Y, IsClosedEmbedding d →
      ∀ h : ∀ k x, d (t k x) = r k (d x), has (cokAction h) (b - a)

namespace WeakAC
variable {D : Type*} {X Y : Type u}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}
  {a b : SYD.Cycle}

variable (A : WeakAC.{u} D)
  {I J : Type} [Fintype I] [Fintype J] {U : I → Type u} {W : J → Type u}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, TopologicalSpace (U i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)] [∀ j, TopologicalSpace (W j)]
  {σ : ∀ i, D → U i →L[ℂ] U i} {ρ : ∀ j, D → W j →L[ℂ] W j}

theorem sum_equiv {c : I → SYD.Cycle} (hu : ∀ i, A.has (σ i) (c i))
    (hw : ∀ j, A.has (ρ j) b)
    (h : ∃ e : (∀ i, U i) ≃L[ℂ] (∀ j, W j),
      ∀ k x, e (piAct σ k x) = piAct ρ k (e x)) :
    ∑ i, c i = (Fintype.card J : ℤ) • b := by
  obtain ⟨e,he⟩ := h
  simpa using A.equiv (A.sum hu) (A.sum (a := fun _ ↦ b) hw) e he

variable [Group D] {K O V : Type*} [Group K] [Fintype O]
  [AddCommGroup V] [Module ℂ V]
  {i : K →* D} {P : Paths V D O}

/-- A nonzero weak cycle requires a point of the specified orbit in
the support of any good associated graded module. -/
def Visible (A : WeakAC.{u} D) (P : Paths V D O) (i : K →* D) (xs : DualPart) : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : D → X →L[ℂ] X} {v : SYD.Cycle}, A.has t v →
    ∀ F : Layers V X, Layers.Good P i t F → v ≠ 0 →
      ∃ x : Module.End ℂ V, HasColumns x xs ∧
        Moment.point x ∈ Module.support (Poly V) F.Gr

end WeakAC

end BMSZ.Analysis.SectionTen
