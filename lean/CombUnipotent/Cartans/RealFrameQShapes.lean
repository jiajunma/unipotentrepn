import CombUnipotent.Cartans.RealFrameQNormalizer
import CombUnipotent.Cartans.RealMatrixSpMarkedShapes

/-! # All real quaternionic subgroups and their signature constraints -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

structure InC (C : ClassicalSpace V) (p q : ℕ) : Prop where
  he : C.ε = -1
  hd : C.d = 1
  hs : C.gradingSignature = (p,q)

structure InD (C : ClassicalSpace V) (n : ℕ) : Prop where
  he : C.ε = 1
  hd : C.d = -1
  hs : C.gradingSignature = (n,n)

theorem InC.all (d : InC C p q) :
    IsCartan C U ↔ ∃ t s r, Nonempty (Standard.Position C U (Chart.quatSympl t s r)) := by
  constructor
  · intro h
    have hh : Even (finrank ℂ V) := by
      rw [← C.gradingSignature_sum]
      exact (C.gradingSignature_even d.he d.hd).1.add (C.gradingSignature_even d.he d.hd).2
    obtain ⟨t,s,r,a,B,⟨v⟩⟩ := (cartan_iff hh).mp h
    have ha := v.no_split (by rw [d.he,d.hd,mul_one])
    rw [Fintype.card_fin] at ha
    subst a
    have he : B = Chart.quatSympl t s r :=
      TypeSpModel.chart_eq (v.he.symm.trans d.he) (v.hd.symm.trans d.hd)
    subst B
    exact ⟨_,_,_,⟨v⟩⟩
  · rintro ⟨_,_,_,⟨v⟩⟩
    exact v.isCartan

theorem InD.all (d : InD C n) :
    IsCartan C U ↔ ∃ t s, Nonempty (Standard.Position C U (Chart.quatOrth t s)) := by
  constructor
  · intro h
    have hh : Even (finrank ℂ V) := by
      rw [← C.gradingSignature_sum,d.hs]
      exact Even.add_self _
    obtain ⟨t,s,r,a,B,⟨v⟩⟩ := (cartan_iff hh).mp h
    have ha := v.no_split (by rw [d.he,d.hd,one_mul])
    rw [Fintype.card_fin] at ha
    have hr := v.single_color d.hd
    subst r a
    have he : B = Chart.quatOrth t s :=
      TypeSpModel.chart_eq (v.he.symm.trans d.he) (v.hd.symm.trans d.hd)
    subst B
    exact ⟨_,_,⟨v⟩⟩
  · rintro ⟨_,_,⟨v⟩⟩
    exact v.isCartan

end BMSZ.Counting.CartanQ.Langlands
