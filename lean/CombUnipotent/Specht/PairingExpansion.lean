import CombUnipotent.Specht.PairingColumns

/-! # The multiplicity-free expansion of the permutation character on matchings -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation

theorem read_nonzero (s : Tableau n P) (h : EvenRows P) :
    readPairs n (P.colLen 0) (polytabloid s) (rowPairing s h) ≠ 0 := by
  let m := rowPairing s h
  let C (g : columnGroup s) := Constant m (rowWord s ∘ (g.val⁻¹ : Perm (Fin n)))
  let := Fintype.ofFinite (columnGroup s)
  have hC : C 1 := by
    change Constant m (rowWord s ∘ ((1 : Perm (Fin n))⁻¹ : Perm (Fin n)))
    rw [inv_one]
    exact row_constant s h
  have hp : 0 < #(univ.filter C) := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,hC⟩⟩
  suffices he : readPairs n (P.colLen 0) (polytabloid s) m = (#(univ.filter C) : ℂ) from
    he.trans_ne (Nat.cast_ne_zero.mpr hp.ne')
  rw [← sum_boole]
  unfold polytabloid
  simp only [map_sum,Finset.sum_apply]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [map_smul,wordRep_single,Pi.smul_apply,read_single]
  change signC g.val * (if C g then 1 else 0) = if C g then 1 else 0
  by_cases hc : C g
  · rw [ite_eq_left hc,mul_one,surviving_sign s h g hc]
  · simp [hc]

def realize (s : Tableau n P) : (spechtRep s).IntertwiningMap (action n) :=
  (readPairs n (P.colLen 0)).comp
    { toLinearMap := (spechtSub s).toSubmodule.subtype
      isIntertwining' := fun _ ↦ rfl }

theorem realize_ne_zero (s : Tableau n P) (h : EvenRows P) : realize s ≠ 0 := by
  intro he
  let x : Specht s := ⟨polytabloid s,mem_cyclic _ _⟩
  exact read_nonzero s h
    (congrArg (fun F : (spechtRep s).IntertwiningMap (action n) ↦ F x (rowPairing s h)) he)

theorem matching_pos (P) (hp : P ∈ level n) (h : EvenRows P) : 0 < mult (action n) P := by
  let s := canonicalTableau P (mem_level.mp hp)
  rw [mult_eq _ s]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨realize s,realize_ne_zero s h⟩

theorem matching_expansion {t : ℕ} (s : Tableau (2*t) P) :
    Module.finrank ℂ ((spechtRep s).IntertwiningMap (action (2*t))) =
      if EvenRows P then 1 else 0 := by
  rw [← mult_eq _ s]
  refine sharp_mult (A := EvenRows) (ρ := action (2*t)) matching_pos ?_
    (by simpa using Fintype.card_congr s.symm)
  rw [Module.finrank_pi]
  exact match_bound t

end BMSZ.Counting.Matching
