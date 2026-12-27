import CombUnipotent.Theory.SectionFull

/-! # Multiplication of normalized smooth sections by a component character -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

variable [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action H} {Y : Action G} {S : Sections A X Y}
    {Z : Set (ℝ → G)}
    {X' : Action M} {Y' : Action G} {S' : Sections A X' Y'} {δ : G →* ℂ}

open GoodTower (twist)
open Analysis.OpenCell.Compact (Direction)

/-- Compatibility with the Levi action on the fibre. -/
structure Change (S : Sections A X Y) (S' : Sections A X' Y') (δ : G →* ℂ) where
  e : X.V ≃L[ℂ] X'.V
  comm : ∀ (q : Q) x, e (δ q.val • X.act (S.levi q) x) = X'.act (S'.levi q) (e x)

namespace Change
variable (c : Change S S' δ)

def inverse (hδ : ∀ a, δ a * δ a = 1) : Change S' S δ where
  e := c.e.symm
  comm q x := by
    apply c.e.injective
    rw [c.e.apply_symm_apply]
    have h := c.comm q (c.e.symm x)
    rw [c.e.apply_symm_apply] at h
    rw [← h,← map_smul,← mul_smul,hδ,one_smul]

def family (a : G) : Y.V →L[ℂ] X'.V :=
  δ a • (c.e.toContinuousLinearMap.comp (value S a))

theorem family_apply (y : Y.V) (a : G) :
    c.family a y = δ a • c.e (S.realize y a) := rfl

theorem covariance (y : Y.V) : Covariant S' (fun a ↦ c.family a y) := by
  intro q a
  simp only [c.family_apply,map_mul,S.covariance,map_smul]
  rw [← c.comm,map_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem smooth (m : Full S Z) (hc : Continuous δ) (hδ : ∀ a, δ a * δ a = 1)
    (dirs : ∀ d ∈ Z, Direction d) (y : Y.V) : Smooth Z (fun a ↦ c.family a y) := by
  apply ((m.smooth y).comp c.e.toContinuousLinearMap).character δ hc
  intro d hd t
  rw [← add_halves t,(dirs d hd).add,map_mul,hδ]

theorem transfer (m : Full S Z) (n : Full S' Z) (hc : Continuous δ)
    (hδ : ∀ a, δ a * δ a = 1) (dirs : ∀ d ∈ Z, Direction d) :
    ∃ T : Y.V →L[ℂ] Y'.V, ∀ y a, S'.realize (T y) a = δ a • c.e (S.realize y a) :=
  n.lift m.complete c.family (c.smooth m hc hδ dirs) c.covariance

end Change
end SmoothInduction

end BMSZ.Theory
