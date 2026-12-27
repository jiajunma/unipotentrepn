import CombUnipotent.Cartans.QuatCLine

/-! # Which real quaternionic Cartans carry admissible frames -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit Diagonal
variable {T K G : Type} {u t : ℕ}

/-- The D* condition chooses one orientation of the signed charts.
In the symplectic case use all charts. -/
def Admits (orthogonal : Bool) (u : ℕ) (G T K : Type) [Fintype G] [Fintype T] [Fintype K] : Prop :=
  ∃ (e : Letters u ⊕ G ≃ Axis T K) (v : SignedPerm (Axis T K)),
    Good (colors e v) ∧ (orthogonal → parity v = 1)

def coords (a : Fin u ⊕ Fin t ≃ T) (b : G ≃ Letters t ⊕ K) :
    Letters u ⊕ G ≃ Axis T K :=
  ((Equiv.sumCongr (Equiv.refl _) b).trans (letters _ _ _)).trans
    (Equiv.sumCongr (doubleMap a) (Equiv.refl _))

theorem coords_good (a : Fin u ⊕ Fin t ≃ T) (b : G ≃ Letters t ⊕ K) :
    Good (colors (coords a b) 1) := by
  rw [colors_one]
  constructor
  · intro i
    obtain ⟨x,rfl⟩ := a.surjective i
    rcases x with _|_ <;> simp [coords,letters,doubleMap,coloring]
  · intro j
    simp [coords,letters,doubleMap,coloring]

variable [Fintype T] [Fintype K] [Fintype G]

theorem admissible_iff (orthogonal : Bool) :
    Admits orthogonal u G T K ↔
      ∃ t : ℕ, Fintype.card T = u+t ∧ 2*t+Fintype.card K = Fintype.card G := by
  constructor
  · rintro ⟨e,v,hv,_⟩
    have ha := occurrences_total (pairs (colors e v))
    obtain ⟨hb,hg⟩ := sizes e v hv
    rw [Fintype.sum_bool] at ha
    simp only [Letters,Doubled,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hb
    exact ⟨_,by omega,hg⟩
  · rintro ⟨t,hT,hG⟩
    let a : Fin u ⊕ Fin t ≃ T := Fintype.equivOfCardEq (by simp [hT])
    let b : G ≃ Letters t ⊕ K := Fintype.equivOfCardEq (by
      simp only [Letters,Doubled,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_bool]
      omega)
    exact ⟨coords a b,1,coords_good a b,fun _ ↦ map_one _⟩

theorem orientation_free (u : ℕ) (G T K : Type) [Fintype G] [Fintype T] [Fintype K] :
    Admits true u G T K ↔ Admits false u G T K := by rw [admissible_iff,admissible_iff]

variable {xs : DualPart} {s : Analysis.Kind}

abbrev half (h : DualOrbit xs (root s)) := (Bad.half (badDiagram h) true).card

theorem twice_half (h : DualOrbit xs (root s)) (hs : s = .Cstar ∨ s = .Dstar) :
    2*half h = rankB xs s := by
  rw [two_mul]
  rcases hs with rfl|rfl <;> exact left_rank h

end BMSZ.Counting.CartanQ
