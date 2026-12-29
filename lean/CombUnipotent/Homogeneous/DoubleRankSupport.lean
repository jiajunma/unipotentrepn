import CombUnipotent.Homogeneous.DoubleRankSignatures

/-! # Support of signed induction with trailing zero columns -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

/-- Induction commutes with trailing zero padding as an equality
of column functions, including when the source is empty. -/
theorem induction_columns {ys : DualPart} (b : Analysis.Kind) (k : ℕ)
    (he : ∀ j, xs.getD j 0 = ys.getD j 0) (i : ℕ) :
    (induceComplex b k xs).getD i 0 = (induceComplex b k ys).getD i 0 := by
  have hf : first xs = first ys := he 0
  unfold induceComplex induce
  rw [hf]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | i+3 =>
    simpa only [Triple.cols,get_tail,List.tail_cons] using he (i+1)

/-- Every nonzero coordinate of the signed induction lies on
the specified doubled orbit and has the prescribed signature. -/
theorem double_support (h : Situation b xs E) (hn : 2 ≤ xs.sum)
    (he : quaternionic b → xs.sum % 2 = 0) {z : Point}
    (hz : inductionMap b.dual (kappa b xs.sum (cols E).sum) (basis E) z ≠ 0) :
    ∃ Z, Typed b.dual Z ∧ sig Z = sig E + eqPair (kappa b xs.sum (cols E).sum) ∧
      HasShape Z (doubledOrbit b xs (cols E).sum) ∧ point Z = z := by
  obtain ⟨Z,hw,ht,hs,hc,_⟩ :=
    (h.permitted hn he).induction_spec (Finsupp.mem_support_iff.mpr hz)
  refine ⟨Z,ht,hs,?_,hw⟩
  intro i
  rw [hc]
  exact induction_columns _ _ h.shape i

end BMSZ.Homogeneous
