import CombUnipotent.Cartans.RealFrameQPhysical

/-! # Canonical marked families on the two actual quaternionic shapes -/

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

namespace CShape
variable (x : CShape u G p q) (d : InC C p q)

def pairsOrder : Fin u ⊕ Fin x.t ≃ Fin x.pairs :=
  finSumFinEquiv.trans (finCongr x.sizes.1.symm)

abbrev matrix := modelC x.pairsOrder x.s x.r

abbrev chamber := (x.matrix.source x.order).symm.trans (Fintype.equivFin _)

abbrev Local (C : ClassicalSpace V) := Marked C x.matrix x.order x.chamber

def origin : x.Local C :=
  Marked.make (M := x.matrix) (d.place x).2 x.chamber 1 (canonical _ _ _)

theorem start : (x.origin d).read = 1 :=
  Marked.read_make (M := x.matrix) (d.place x).2 x.chamber 1 (canonical _ _ _)

theorem complete (y : x.Local C) : ∃ w, (x.origin d).Related y (x.physical.into w) := by
  obtain ⟨g,w,hg⟩ := x.frame y.read y.good
  exact ⟨w,(x.origin d).transitive y _ (x.start d) g hg⟩

end CShape

namespace DShape
variable (x : DShape u G) (d : InD C (2*u+Fintype.card G))

def pairsOrder : Fin u ⊕ Fin x.t ≃ Fin x.pairs :=
  finSumFinEquiv.trans (finCongr x.sizes.1.symm)

abbrev matrix := modelD x.pairsOrder x.k

abbrev chamber := (x.matrix.source x.order).symm.trans (Fintype.equivFin _)

abbrev Local (C : ClassicalSpace V) := Marked C x.matrix x.order x.chamber

def origin : x.Local C :=
  Marked.make (M := x.matrix) (d.place x).2 x.chamber 1 (canonical _ _ _)

theorem start : (x.origin d).read = 1 :=
  Marked.read_make (M := x.matrix) (d.place x).2 x.chamber 1 (canonical _ _ _)

theorem oriented : (x.origin d).preferred :=
  (x.origin d).preferred_iff.mpr (by rw [x.start d,map_one])

theorem complete (y : x.Local C) (h : y.preferred) :
    ∃ w, (x.origin d).Related y (x.physical.into w) := by
  obtain ⟨g,w,hg⟩ := x.frame y.read y.good (y.preferred_iff.mp h)
  exact ⟨w,(x.origin d).transitive y _ (x.start d) g hg⟩

end DShape

end BMSZ.Counting.CartanQ
