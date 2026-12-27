import CombUnipotent.CountingProof.LegacyTagSwap
import CombUnipotent.CountingProof.LegacyOrdinary

/-! # The B table, the two-variable polynomial and the checked count -/

namespace BMSZ.Counting.LegacyTag
open DualPart Orbit SignatureCounts Cells Pieri

variable {xs : DualPart} {w : PPSet} {z : Signs}

/-- Different choices yield distinct keys even after the zero columns
are discarded. The left diagram alone already determines the choice. -/
theorem left_injective (xs : DualPart) :
    Function.Injective (fun w : Selected xs .Bplus ↦ L xs .Bplus w.val) := by
  have sub (u v : Selected xs .Bplus) (he : L xs .Bplus u.val = L xs .Bplus v.val) :
      u.val ⊆ v.val := by
    intro k hk
    by_contra hn
    have hp := (mem_primitivePairs xs .Bplus k).mp
      ((Finset.mem_powerset.mp u.property) hk)
    have hu := congrArg Prod.fst (shapes_pair xs .Bplus u.val k)
    have hv := congrArg Prod.fst (shapes_pair xs .Bplus v.val k)
    have hc := congrArg (fun p : YoungDiagram ↦ p.colLen (leftSlot .Bplus k)) he
    have hz := (hu.symm.trans hc).trans hv
    simp [pairHeights,oddRows,hk,hn] at hz
    omega
  exact fun u v he ↦ Subtype.ext (Finset.Subset.antisymm (sub u v he) (sub v u he.symm))

abbrev Untagged (xs : DualPart) :=
  Σ w : Selected xs .Bplus, Diagram (L xs .Bplus w.val) (R xs .Bplus w.val)

theorem number_of_diagrams (h : OrbitInput xs .Bplus) :
    Nat.card (Untagged xs) = countPBP xs .Bplus * 2 ^ (primitivePairs xs .Bplus).card := by
  let e : Untagged xs ≃ Family xs .Bplus := Equiv.sigmaCongrRight fun _ ↦ (ordinary _ _ _).symm
  rw [Nat.card_congr (e.trans (familyEquiv h.parity)),Nat.card_prod,
    Nat.card_eq_fintype_card,countPBP_special h,Nat.card_eq_fintype_card,
    Fintype.card_coe,card_selections]

theorem row_polynomial (h : OrbitInput xs .Bplus) (hw : w ∈ selections xs .Bplus) (z : Signs) :
    (Nat.card (Row xs w z) : ℤ) =
      if z.1 % 2 = 0 then (Legacy.bdPolynomial true xs).coeff (LegacyStar.exponent z) else 0 := by
  have hb : coeff (termsB xs w) z = bdCount true xs z := bdCount_eq (b := true) h hw z
  rw [row_count,Legacy.polynomial_coeff (b := true) h,hb]
  split <;> simp

theorem table_row (h : OrbitInput xs .Bplus) (hw : w ∈ selections xs .Bplus) (z : Signs) :
    Nat.card (TableAt xs z) = 2 ^ (primitivePairs xs .Bplus).card * Nat.card (Row xs w z) := by
  have he : ∅ ∈ selections xs .Bplus := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hb : coeff (termsB xs w) z = coeff (termsB xs ∅) z :=
    (bdCount_eq (b := true) h hw z).trans (bdCount_eq (b := true) h he z).symm
  rw [table_count h,row_count,hb]
  split
  · rfl
  · simp

theorem form_odd (h : OrbitInput xs .Bplus) (hz : Form xs .B z) :
    (z.1 + z.2) % 2 = 1 := by
  have hs : xs.sum % 2 = 0 := h.dualOrbit.size
  have hd : z.1 + z.2 = xs.sum+1 := hz.dimension
  omega

theorem row_form (h : OrbitInput xs .Bplus) (hw : w ∈ selections xs .Bplus)
    (hz : Form xs .B z) :
    (Nat.card (Row xs w (normalize z)) : ℤ) =
      (Legacy.bdPolynomial true xs).coeff (LegacyStar.exponent z) := by
  rw [row_normalized xs w (form_odd h hz),Legacy.polynomial_coeff (b := true) h]
  exact congrArg Nat.cast (show coeff (termsB xs w) z = bdCount true xs z from
    bdCount_eq (b := true) h hw z)

theorem table_checked (h : OrbitInput xs .Bplus) (hz : Form xs .B z) (i : Branch) :
    count? xs .B z i = some (Nat.card (TableAt xs (normalize z))) := by
  have ho : DualOrbit xs (root .B) := h.dualOrbit
  rw [count?,ite_eq_left ⟨ho,hz⟩,count_eq ho,good_only (s := .B) h,
    table_normalized h (form_odd h hz)]

end BMSZ.Counting.LegacyTag
