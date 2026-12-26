import CombUnipotent.Cell.StandardWeights

/-! # Restoring all strings after merging the two parities -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open DualPart Orbit Diagonal

variable {xs : DualPart} {p : ℕ} {z : ℤ}

def hasWeight (z : ℤ) (d : ℕ) : Bool := decide (z.natAbs < d ∧ z%2 ≠ d%2)

def columnIndex (hs : xs.SortedGE) (z : ℤ) (d : Fibre hs z) :
    {j : Fin xs.length // hasWeight z (xs.get j)} := by
  obtain ⟨hi,he⟩ := in_column d
  have hj : d.val.val.2 < xs.length := by
    by_contra hn
    simp [List.getD,hn] at hi
  refine ⟨⟨d.val.val.2,hj⟩,?_⟩
  rw [hasWeight,decide_eq_true_eq]
  have hk : xs.get ⟨d.val.val.2,hj⟩ = xs.getD d.val.val.2 0 := by simp [List.getD,hj]
  rw [hk]
  exact ⟨hi,by omega⟩

theorem column_bijective (hs : xs.SortedGE) (z : ℤ) :
    Function.Bijective (columnIndex hs z) := by
  constructor
  · intro d e h
    have hj : d.val.val.2 = e.val.val.2 := congrArg (fun v ↦ v.val.val) h
    have hd := (in_column d).2
    have he := (in_column e).2
    rw [hj] at hd
    exact Subtype.ext (Subtype.ext (Prod.ext (by omega) hj))
  · rintro ⟨j,hj⟩
    rw [hasWeight,decide_eq_true_eq,show xs.get j = xs.getD j.val 0 by simp [List.getD]] at hj
    let i : ℕ := ((xs.getD j.val 0 : ℤ) - 1 - z).toNat / 2
    have hi : i < xs.getD j.val 0 := by unfold i; omega
    have he : (xs.getD j.val 0 : ℤ) - 1 - 2*i = z := by unfold i; omega
    have hv : (i,j.val) ∈ (diagram xs hs).cells := by
      rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,column_diagram]
      exact hi
    refine ⟨⟨⟨(i,j.val),hv⟩,?_⟩,rfl⟩
    rw [stringWeight,column_diagram]
    exact he

theorem all_strings (hs : xs.SortedGE) (z : ℤ) :
    freq (stringWeight (μ := diagram xs hs)) z = xs.countP (hasWeight z) := by
  rw [freq_eq,Fintype.card_congr (Equiv.ofBijective _ (column_bijective hs z)),
    Fintype.card_subtype,← List.countP_ofFn,List.ofFn_get]

theorem mixed_freq {γ : RootType} (h : DualOrbit xs γ) (z : ℤ) :
    freq (stringWeight (μ := diagram xs h.sorted)) z =
    freq (stringWeight (μ := diagram (glRaw [] (glColumns xs γ)) (glRaw_sorted [] _))) z +
      freq (stringWeight (μ := diagram (goodRows xs γ) h.good.sorted)) z := by
  rw [all_strings,all_strings,all_strings,(glRaw_perm [] _).countP_eq]
  conv_lhs => rw [← h.decomposition,(glRaw_perm _ _).countP_eq]
  simp only [List.countP_append,List.countP_nil]
  omega

variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℤ} {y : J → ℤ}

theorem sum_freq (x : I → ℤ) (y : J → ℤ) (z : ℤ) :
    freq (Sum.elim x y) z = freq x z + freq y z := Fintype.sum_sum_type _

theorem sum_standard (δ : ℕ) (x : I → ℤ) (y : J → ℤ) (z : ℤ) :
    freq (standardWeights δ (Sum.elim x y)) z =
    freq (standardWeights 0 x) z + freq (standardWeights δ y) z := by
  rw [standard_freq,standard_freq,standard_freq,sum_freq,sum_freq]
  split <;> omega

theorem IsSpectrum.combine {γ : RootType} (h : DualOrbit xs γ)
    (hx : IsSpectrum 0 x (diagram (glRaw [] (glColumns xs γ)) (glRaw_sorted [] _)))
    (hy : IsSpectrum (extra γ) y (diagram (goodRows xs γ) h.good.sorted)) :
    IsSpectrum (extra γ) (Sum.elim x y) (diagram xs h.sorted) := by
  intro z
  rw [sum_standard,hx z,hy z,mixed_freq h]

end

end BMSZ.Counting.Symbols
