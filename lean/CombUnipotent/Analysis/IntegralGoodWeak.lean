import CombUnipotent.Analysis.IntegralGoodRank

/-! # Weak associated cycles from ranks on the open orbits -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD Moment
open scoped Classical

universe u

/-- Representatives of the open orbits and the ideal of their closure.
Only vanishing at the representatives is needed below. -/
structure OrbitRanks (V : Type*) [AddCommGroup V] [Module ℂ V] (xs : DualPart) where
  points : Finset SYD.Point
  matrix : SYD.Point → Module.End ℂ V
  column : ∀ j ∈ points, HasColumns (matrix j) xs
  ideal : Ideal (Poly V)
  vanish : ∀ j ∈ points, ideal ≤ (Moment.point (matrix j)).asIdeal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {xs : DualPart}

namespace OrbitRanks
variable (O : OrbitRanks V xs)
  (E : Type*) [AddCommGroup E] [Module (Poly V) E] [Module ℂ E] [IsScalarTower ℂ (Poly V) E]

def weak (n : ℕ) : SYD.Cycle :=
  ∑ j ∈ O.points, Finsupp.single j
    ((∑ k ∈ Finset.range n, finrank ℂ (Fibre (Layer E O.ideal k) (O.matrix j))) : ℤ)

def reads (u : SYD.Cycle) : Prop :=
  ∃ n, power E O.ideal n = ⊥ ∧
    (∀ k < n, Module.Finite (Poly V) (Layer E O.ideal k)) ∧ u = O.weak E n

theorem visible {w : SYD.Cycle} (h : O.reads E w) (hw : w ≠ 0) :
    ∃ x : Module.End ℂ V, HasColumns x xs ∧ Moment.point x ∈ Module.support (Poly V) E := by
  obtain ⟨n,_,_,rfl⟩ := h
  by_contra! hn
  apply hw
  apply Finset.sum_eq_zero
  intro j hj
  have hz := layer_rank_zero E (O.vanish j hj) (hn _ (O.column j hj))
  simp [hz]

end OrbitRanks

namespace WeakAC

variable {K D I : Type*} [Group K] [Group D] [Fintype I]
  {i : K →* D} {P : Paths V D I} {O : OrbitRanks V xs} {A : WeakAC.{u} D}

/-- Identification of the representation-theoretic assignment with §8.1.
The same statement is used for all good filtrations. -/
def Graded (A : WeakAC.{u} D) (P : Paths V D I) (i : K →* D)
    (O : OrbitRanks V xs) : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : D → X →L[ℂ] X} {w : SYD.Cycle} {F : Layers V X},
    Layers.Good P i t F → (A.has t w ↔ O.reads F.Gr w)

theorem Graded.visible (h : A.Graded P i O) : A.Visible P i xs :=
  fun hw _ hf hn ↦ O.visible _ ((h hf).mp hw) hn

variable {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X] {F : Layers V X} {t : D → X →L[ℂ] X}

theorem Graded.character (h : A.Graded P i O) (hf : Layers.Good P i t F)
    (hp : P.Doubles) (χ : D →* ℂ) (hc : ∀ g, χ g * χ g = 1) (w : SYD.Cycle) :
    A.has (byCharacter χ t) w ↔ A.has t w :=
  (h (hf.character hp χ hc)).trans (h hf).symm

theorem Graded.determinant (h : A.Graded P i O) (hf : Layers.Good P i t F)
    [FiniteDimensional ℂ V] (hp : P.Doubles) {C : ClassicalSpace V}
    (π : D →* C.realGroup) (w : SYD.Cycle) :
    A.has (byCharacter (Moment.determinant π) t) w ↔ A.has t w :=
  (h (hf.determinant hp π)).trans (h hf).symm

end WeakAC

end BMSZ.Analysis.SectionTen
