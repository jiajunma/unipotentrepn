import CombUnipotent.Analysis.IntegralTenStage
import CombUnipotent.Analysis.PositiveBounded

/-! # Recovering the hypotheses of the growth theorem from consecutive stages -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial

/-- Dimensions of the next group, whenever the partition is nonempty. -/
def Predecessor (A : Stage) : Prop :=
  ∀ y ys, A.rows = y :: ys → ∃ t : Signature, t.kind = A.sig.kind.dual ∧
    (t.dim : ℝ) = (ys.sum : ℝ) + t.kind.shift

structure Successor (S A : Stage) (x : ℕ) : Prop where
  rows : S.rows = x :: A.rows
  dual : A.sig.kind = S.sig.kind.dual

variable {S A : Stage} {x : ℕ}

namespace Successor
variable (h : Successor S A x)
include h

theorem predecessor : Predecessor S := by
  intro y ys hy
  have ht := List.cons.inj (hy.symm.trans h.rows)
  rw [ht.2]
  exact ⟨_,h.dual,A.dimension⟩

theorem pos : 0 < x := S.positive _ (by rw [h.rows]; exact List.mem_cons_self)

theorem delete : Neutral.Delete S.sig A.sig x A.rows :=
  Neutral.Delete.of_dimensions h.dual h.pos (h.rows ▸ S.dimension) A.dimension

theorem order : S.order = A.sig.dim - S.sig.kind.nu S.sig.dim := by
  rw [Stage.order,h.rows,A.dimension,h.dual]

theorem growth (ha : Predecessor A) : GrowthStep S.sig A.sig A.order := by
  have hd := S.dimension
  rw [h.rows] at hd
  have hd' := A.dimension
  cases he : A.rows with
  | nil =>
    rw [he] at hd hd'
    apply GrowthStep.last x h.dual h.pos
    · simpa using hd
    · simpa using hd'
    · simp [Stage.order,he]
  | cons y ys =>
    obtain ⟨t,ht,ht'⟩ := ha _ _ he
    have h₀ := S.sorted
    have h₁ : 0 < y := A.positive _ (by rw [he]; exact List.mem_cons_self)
    rw [h.rows,he,List.pairwise_cons] at h₀
    rw [he] at hd hd'
    have he' : t.kind = S.sig.kind := by
      rw [ht,h.dual]
      cases S.sig.kind <;> rfl
    exact GrowthStep.more t x y ys ⟨h.dual,he',h₁,h₀.1 _ List.mem_cons_self,hd,hd',ht'⟩
      (by rw [Stage.order,he,ht',ht])

theorem over (ha : Predecessor A) :
    A.sig.kind.nu A.sig.dim + A.sig.kind.extra - S.sig.dim < A.order ∧
    -S.sig.kind.p₀ S.sig.dim A.sig.dim - 1 < A.order :=
  (h.growth ha).margins.2.2.2

end Successor

end InductionStep

end BMSZ.Analysis.SectionTen
