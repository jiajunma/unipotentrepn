import CombUnipotent.Cartans.RealFrameQPointSigns

/-! # Uniqueness of the shape on each individual real subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

open Langlands

def CShape.occurs (C : ClassicalSpace V) (U : Subgroup (V ≃ₗ[ℂ] V))
    (x : CShape u G p q) : Prop := ∃ y : x.Common C, y.group = U

def DShape.occurs (C : ClassicalSpace V) (U : Subgroup (V ≃ₗ[ℂ] V))
    (x : DShape u G) : Prop := ∃ y : x.Common C, y.group = U ∧ y.preferred

omit [FiniteDimensional ℂ V] in
theorem CShape.occurs_iff (x : CShape u G p q) : x.occurs C U ↔ Nonempty (AtC C U x) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.place⟩
  · rintro ⟨a⟩
    exact ⟨Marked.make (M := x.matrix) a x.commonOrder 1 (by
      rw [source,order_colors]
      exact canonical _ _ _),rfl⟩

theorem DShape.occurs_iff (x : DShape u G) : x.occurs C U ↔ Nonempty (AtD C U x) := by
  constructor
  · rintro ⟨y,rfl,_⟩
    exact ⟨y.place⟩
  · rintro ⟨a⟩
    have hg : Good (colors x.source 1) := by
      rw [source,order_colors]
      exact canonical _ _ _
    refine ⟨Marked.make (M := x.matrix) a x.commonOrder 1 hg,rfl,?_⟩
    erw [Marked.preferred_iff,Marked.read_make,map_one]

theorem all_C (d : InC C p q) :
    SupportsC C U u G ↔ ∃! x : CShape u G p q, x.occurs C U := by
  rw [d.support]
  constructor
  · rintro ⟨x,⟨a⟩⟩
    refine ⟨x,x.occurs_iff.mpr ⟨a⟩,?_⟩
    intro y hy
    obtain ⟨b⟩ := y.occurs_iff.mp hy
    exact (unique_C b a).mp (a.conjugate a)
  · rintro ⟨x,hx,_⟩
    exact ⟨x,x.occurs_iff.mp hx⟩

theorem all_D :
    SupportsD C U u G ↔ ∃! x : DShape u G, x.occurs C U := by
  rw [support_D]
  constructor
  · rintro ⟨x,⟨a⟩⟩
    refine ⟨x,x.occurs_iff.mpr ⟨a⟩,?_⟩
    intro y hy
    obtain ⟨b⟩ := y.occurs_iff.mp hy
    exact (unique_D b a).mp (a.conjugate a)
  · rintro ⟨x,hx,_⟩
    exact ⟨x,x.occurs_iff.mp hx⟩

end BMSZ.Counting.CartanQ
