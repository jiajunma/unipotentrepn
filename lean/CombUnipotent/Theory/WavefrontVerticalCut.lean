import CombUnipotent.Theory.WavefrontGermScope

/-! # Localizing the Jacobian without changing either character test -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}
  {A : Tests C p.source} {B : Tests C p.target} {hp : Isotropic C P}
  {ν : Measure (Vertical C P)} {S : Set L} {s : Kind} {ys : DualPart}

/-- The two amplitudes vanish outside a common Levi window. -/
def Window (p : CharacterSpace.Parabolic L G) (A : Tests C p.source) (B : Tests C p.target)
    (S : Set L) : Prop :=
  ∀ l ∉ S, A.amp l = 0 ∧ ∀ (k : p.K) (n : p.N),
    B.amp (k.val⁻¹ * p.embed l * n.val * k.val) = 0

def Coordinates.cut (W : Coordinates hp ν p A B) (hS : Window p A B S) :
    Coordinates hp ν p A B where
  matrix := W.matrix
  block := W.block
  J := S.indicator W.J
  c := W.c
  d := W.d
  source l := by
    by_cases h : l ∈ S
    · rw [Set.indicator_of_mem h,W.source]
    rw [Set.indicator_of_notMem h,zero_mul,(hS _ h).1]
  bounded := by
    obtain ⟨K,hK,h⟩ := W.bounded
    refine ⟨K,hK,fun l ↦ ?_⟩
    by_cases hl : l ∈ S
    · rw [Set.indicator_of_mem hl]
      exact h _
    rw [Set.indicator_of_notMem hl,norm_zero]
    exact hK
  measurable := W.measurable
  left := W.left
  right := W.right
  near := by
    obtain ⟨δ,hδ,h⟩ := W.near
    refine ⟨δ,hδ,fun l hl ↦ h _ ?_⟩
    by_cases h' : l ∈ S
    · rwa [Set.indicator_of_mem h'] at hl
    exact (hl (Set.indicator_of_notMem h' _)).elim
  projection := W.projection
  jacobian F hF l := by
    by_cases h : l ∈ S
    · rw [Set.indicator_of_mem h]
      exact W.jacobian F hF l
    simp only [(hS _ h).2,zero_mul,integral_zero,mul_zero,Set.indicator_of_notMem h]

def Context.cut (D : Context hp s ys p) (hS : Window p D.A D.B S) : Context hp s ys p :=
  { D with coords := D.coords.cut hS }

theorem Context.cut_support (D : Context hp s ys p) (hS : Window p D.A D.B S) :
    Function.support (D.cut hS).coords.J ⊆ S := by
  intro l h
  by_contra hl
  exact h (Set.indicator_of_notMem hl D.coords.J)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
