import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.Second

/-! # Rank tests for detecting effective subcycles of a given prediction -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen
open scoped Classical Fibres TensorProduct

variable {α β : Type} {P : Fibres α} {Q : Fibres β}
  {L : P.K →+ Q.K} {p x y : P.K}

/-- Each orbit carrying the prediction has a second target with exact rank there.
For other effective inputs its rank can drop in the quotient. -/
def TestsRanks (P : Fibres α) (Q : Fibres β) (L : P.K →+ Q.K) (p : P.K) : Prop :=
  ∀ i, P.weak p i = 0 ∨ ∃ j, Q.weak (L p) j = P.weak p i ∧
    ∀ y, 0 ≤ y → Q.weak (L y) j ≤ P.weak y i

theorem TestsRanks.vanishes (h : TestsRanks P Q L p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : P.weak p = P.weak x + P.weak y) (hl : Q.weak (L p) = Q.weak (L y)) :
    x = 0 := by
  have h₁ := P.weak_effective ((Fibres.nonneg P).mp hx)
  have h₂ := P.weak_effective ((Fibres.nonneg P).mp hy)
  apply h₁.2
  ext i
  have hp : P.weak p i = P.weak x i + P.weak y i := by rw [he]; rfl
  have hu : 0 ≤ P.weak x i := h₁.1 i
  have hv : 0 ≤ P.weak y i := h₂.1 i
  change P.weak x i = 0
  rcases h i with hz|⟨j,hj,hb⟩
  · omega
  have hm := hb y hy
  rw [hl] at hj
  omega

theorem integral_detection (h : TestsRanks P Q L p) (hx : 0 ≤ x) (hle : x ≤ p)
    (hl : L x = 0) : x = 0 := by
  apply h.vanishes hx (sub_nonneg.mpr hle)
  · rw [map_sub,add_sub_cancel]
  · rw [map_sub,hl,sub_zero]

theorem TestsRanks.detects {a b : LiftClasses} {f : a.B.K →+ b.B.K}
    (h : TestsRanks a.B b.B f a.predicted) : AC.Detects a b f :=
  fun _ ↦ integral_detection h

end BMSZ.Homogeneous
