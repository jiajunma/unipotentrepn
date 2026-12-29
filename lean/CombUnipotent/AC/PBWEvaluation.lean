import CombUnipotent.AC.PBWDirection
import CombUnipotent.AC.ShiftSymbols

/-! # Evaluation at a filtered vector shifts the PBW filtration -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}
attribute [local instance 2000] LieRing.ofAssociativeRing
open BMSZ.Theory.MixedBound UniversalEnvelopingAlgebra

/-- Evaluation in the actual module of the Harish-Chandra pair. -/
def atVector (M : HC s X) (y : X) : algebra Q →ₗ[ℂ] X :=
  (LinearMap.applyₗ y).comp M.fibre.d.toLinearMap

theorem at_one (M : HC s X) (y : X) : atVector M y 1 = y := by
  change M.fibre.d 1 y = y
  rw [map_one]
  rfl

theorem at_mul (M : HC s X) (y : X) (r w : algebra Q) :
    atVector M y (r*w) = M.fibre.d r (atVector M y w) := by
  change M.fibre.d (r*w) y = _
  rw [map_mul]
  rfl

variable [FiniteDimensional ℂ V]
variable (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
  {k : ℕ} {y : X} (hy : y ∈ F.space (k+1))

include hF ha hy

/-- A word of length n has filtration index n+1. -/
theorem level_at (n : ℕ) (r : algebra Q) (hr : r ∈ (pbw Q).V ^ n) :
    atVector M y r ∈ F.space (k+(n+1)) := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero] at hr
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hr
    rw [show algebraMap ℂ (algebra Q) c = c • (1 : algebra Q) by
      rw [Algebra.smul_def,mul_one],map_smul,at_one]
    exact (F.space _).smul_mem _ hy
  | succ n ih =>
    rw [pow_succ'] at hr
    refine Submodule.mul_induction_on
      (C := fun w ↦ atVector M y w ∈ F.space (k+(n+1+1))) hr ?_ ?_
    · intro w hw z hz
      rw [at_mul]
      exact order_one hF ha hw (ih _ hz)
    · intro a b h g
      rw [map_add]
      exact (F.space _).add_mem h g

theorem shifted : Shift (filtration (pbw Q)) F k (atVector M y) := by
  rintro (_|n) r hr
  · rw [(filtration _).start,Submodule.mem_bot] at hr
    rw [hr,map_zero]
    exact (F.space _).zero_mem
  exact level_at hF ha hy n r hr

theorem shifted_act (i : Coordinate (pbw Q).V) (n : ℕ) (r : algebra Q)
    (hr : r ∈ (filtration (pbw Q)).space n) :
    atVector M y ((filtration (pbw Q)).act i r) -
      F.act (index Q i) (atVector M y r) ∈ F.space (k+n) := by
  let w := (coordinates (pbw Q)).choose i
  change atVector M y (w.val * r) - _ ∈ _
  rw [at_mul]
  exact lower_order hF ha (records w).choose_spec (shifted hF ha hy n r hr)

theorem shifted_unit :
    (shifted hF ha hy).graded (identity_symbol (pbw Q)) = F.term (k+1) ⟨y,hy⟩ := by
  rw [identity_symbol,Shift.term]
  exact congrArg (F.term (k+1)) (Subtype.ext (at_one M y))

end BMSZ.AC.Symbols
