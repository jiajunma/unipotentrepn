import CombUnipotent.Theory.GeneralLinearDeckStage

/-! # The diagonal quotient in the metaplectic Levi of Construction, Theorem 2.3 -/

noncomputable section

namespace BMSZ.Theory.MetaplecticLevi
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate
open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two UnitaryLift
open GoodUnitary (Slots)

open Matrix

abbrev Product (T : Tower) (z : Signs) (b : DualPart) :=
  GLUnitary.cover (Slots b) × T.G .M z

variable {T : Tower} {C : Charts T} {S : Stage} {z : Signs}
  (u : Position C S .M z) (d : S.toClassicalGroup.CoverData) (b : DualPart)

theorem linear_square : GLUnitary.deck (Slots b) * GLUnitary.deck (Slots b) = 1 := by
  apply Subtype.ext
  change ((1 : GL (Slots b) ℝ),(-1 : ℂˣ)) * (1,-1) = 1
  simp

include u d

def simultaneous : Product T z b := (GLUnitary.deck _,residual u d)

theorem simultaneous_square : simultaneous u d b * simultaneous u d b = 1 :=
  Prod.ext (linear_square b) (residual_square u d)

theorem simultaneous_central (x : Product T z b) :
    simultaneous u d b * x = x * simultaneous u d b :=
  Prod.ext (GLUnitary.deck_central x.1) (residual_central u d x.2).eq

def diagonal : Subgroup (Product T z b) where
  carrier := {x | x = 1 ∨ x = simultaneous u d b}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl|rfl) (rfl|rfl) <;> simp [simultaneous_square]
  inv_mem' := by
    rintro x (rfl|rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (simultaneous_square u d b))

theorem diagonal_iff (x : Product T z b) :
    x ∈ diagonal u d b ↔ x = 1 ∨ x = simultaneous u d b := Iff.rfl

instance normal : (diagonal u d b).Normal where
  conj_mem x hx g := by
    rw [diagonal_iff] at hx ⊢
    rcases hx with rfl|rfl
    · simp
    · rw [← simultaneous_central,mul_assoc,mul_inv_cancel,mul_one]
      exact Or.inr rfl

abbrev Levi := Product T z b ⧸ diagonal u d b

def quotient : Product T z b →* Levi u d b := QuotientGroup.mk' _

theorem quotient_onto : Function.Surjective (quotient u d b) :=
  QuotientGroup.mk'_surjective _

theorem quotient_iff (x y : Product T z b) :
    quotient u d b x = quotient u d b y ↔
      x = y ∨ x = simultaneous u d b * y := by
  change ((x : Levi u d b) = (y : Levi u d b)) ↔ _
  rw [QuotientGroup.eq_iff_div_mem,diagonal_iff,div_eq_mul_inv,
    mul_inv_eq_one,mul_inv_eq_iff_eq_mul]

theorem quotient_simultaneous : quotient u d b (simultaneous u d b) = 1 := by
  rw [← map_one (quotient u d b),quotient_iff,mul_one]
  exact Or.inr rfl

/-- Either single sign represents the same nontrivial central element. -/
def epsilon : Levi u d b := quotient u d b (GLUnitary.deck _,1)

theorem epsilon_residual : epsilon u d b = quotient u d b (1,residual u d) := by
  rw [epsilon,quotient_iff]
  exact Or.inr (Prod.ext (mul_one _).symm (residual_square u d).symm)

theorem epsilon_ne : epsilon u d b ≠ 1 := by
  rw [ne_eq,epsilon,← map_one (quotient u d b),quotient_iff,mul_one]
  rintro (h|h)
  · exact GLUnitary.deck_ne (congrArg Prod.fst h)
  · exact residual_ne u d (congrArg Prod.snd h.symm)

theorem epsilon_square : epsilon u d b * epsilon u d b = 1 := by
  rw [epsilon,← map_mul]
  exact (congrArg (quotient u d b) (Prod.ext (linear_square b) (one_mul _))).trans (map_one _)

theorem epsilon_central (x : Levi u d b) : Commute (epsilon u d b) x := by
  obtain ⟨g,rfl⟩ := quotient_onto u d b x
  apply Commute.map _ (quotient u d b)
  exact Prod.ext (GLUnitary.deck_central _) (by simp)

end BMSZ.Theory.MetaplecticLevi
