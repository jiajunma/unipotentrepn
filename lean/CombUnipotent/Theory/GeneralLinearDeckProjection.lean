import CombUnipotent.Theory.GeneralLinearDeckQuotient

/-! # The diagonal quotient is a double cover of the matrix Levi -/

noncomputable section

namespace BMSZ.Theory.MetaplecticLevi
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate
open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two UnitaryLift
open GoodUnitary (Slots)

open Matrix

variable {T : Tower} {C : Charts T} {S : Stage} {z : Signs}
  (u : Position C S .M z) (d : S.toClassicalGroup.CoverData) (b : DualPart)

abbrev LinearLevi (S : Stage) (b : DualPart) :=
  GL (Slots b) ℝ × S.native.defining.space.realGroup

def matrixMap : Product T z b →* LinearLevi S b :=
  (GLUnitary.projection _).prodMap
    (S.native.defining.data.rep.comp u.group.symm.toMonoidHom)

theorem matrixMap_onto : Function.Surjective (matrixMap u b) := by
  rintro ⟨g,h⟩
  obtain ⟨x,rfl⟩ := GLUnitary.projection_onto _ g
  obtain ⟨y,rfl⟩ := S.toClassicalGroup.onto h
  exact ⟨(x,u.group y),Prod.ext rfl
    (congrArg S.native.defining.data.rep (u.group.symm_apply_apply y))⟩

include u d

theorem residual_kernel (x : T.G .M z) :
    S.native.defining.data.rep (u.group.symm x) = 1 ↔ x = 1 ∨ x = residual u d := by
  obtain ⟨g,rfl⟩ := u.group.surjective x
  rw [u.group.symm_apply_apply,residual]
  constructor
  · intro h
    by_cases he : g = 1
    · exact Or.inl (by rw [he,map_one])
    · exact Or.inr (congrArg u.group ((unique_deck d u.kind).unique ⟨h,he⟩
        ⟨stageDeck_kernel _ _,stageDeck_ne _ _⟩))
  · rintro (h|h)
    · rw [u.group.injective (h.trans (map_one _).symm),map_one]
    · rw [u.group.injective h,stageDeck_kernel]

theorem diagonal_kernel : diagonal u d b ≤ (matrixMap u b).ker := by
  intro x hx
  change matrixMap u b x = 1
  rcases (diagonal_iff u d b x).mp hx with rfl|rfl
  · exact map_one _
  · exact Prod.ext GLUnitary.projection_deck ((residual_kernel u d _).mpr (Or.inr rfl))

def forget : Levi u d b →* LinearLevi S b :=
  QuotientGroup.lift _ (matrixMap u b) (diagonal_kernel u d b)

theorem forget_apply (g : Product T z b) :
    forget u d b (quotient u d b g) = matrixMap u b g := rfl

theorem forget_onto : Function.Surjective (forget u d b) := by
  intro g
  obtain ⟨x,rfl⟩ := matrixMap_onto u b g
  exact ⟨quotient u d b x,rfl⟩

theorem forget_epsilon : forget u d b (epsilon u d b) = 1 := by
  rw [epsilon,forget_apply]
  exact Prod.ext GLUnitary.projection_deck ((residual_kernel u d _).mpr (Or.inl rfl))

theorem forget_kernel (g : Levi u d b) :
    forget u d b g = 1 ↔ g = 1 ∨ g = epsilon u d b := by
  constructor
  · obtain ⟨⟨x,y⟩,rfl⟩ := quotient_onto u d b g
    intro h
    have hx : GLUnitary.projection _ x = GLUnitary.projection _ 1 :=
      (congrArg Prod.fst h).trans (map_one _).symm
    have hy := (residual_kernel u d y).mp (congrArg Prod.snd h)
    rw [GLUnitary.fiber,mul_one] at hx
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (epsilon_residual u d b).symm
    · exact Or.inr rfl
    · exact Or.inl (quotient_simultaneous u d b)
  · rintro (rfl|rfl)
    · exact map_one _
    · exact forget_epsilon _ _ _

theorem forget_fiber (g h : Levi u d b) :
    forget u d b g = forget u d b h ↔ g = h ∨ g = epsilon u d b * h := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,forget_kernel,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]

end BMSZ.Theory.MetaplecticLevi
