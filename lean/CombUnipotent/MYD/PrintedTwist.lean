import CombUnipotent.MYD.TwistDiscrepancy

/-! # Exact range of the printed type B exponent in Construction (11.10)

The only change made to (11.11)–(11.14) is to replace the exponent on the
intermediate diagram by (pₜ - qₜ) / 2 + 1. The inner cycle and the two
truncations are those of the corrected one-step algorithm.
-/

namespace ACResult

/-- A summand of (11.11)–(11.14) with the intermediate exponent explicit. -/
def atExponent (L : ACResult) (j k p q : ℤ) (e : Fin 2) : ACResult :=
  family (L.map fun r ↦ (r.1, ILS.charTwistCM (ILS.augment (k,k) r.2) j)) p q e

theorem atExponent_succ (L : ACResult) (τ : PBP) (k p q : ℤ) (e : Fin 2) :
    L.atExponent (τ.paperGammaTau + 1) k p q e =
      ((L.intermediate τ k).family p q e).extra := by
  by_cases h : 0 ≤ p ∧ 0 ≤ q
  · by_cases he : e = 1 <;>
      simp [atExponent, intermediate, family, h, he, extra, augment, twistBD,
        ILS.augment, ILS.extra_twist, ILS.extra_augment, Function.comp_def]
  · simp [atExponent, family, h, extra]

end ACResult

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD ACResult
variable {dp : DualPart} {τ : PBP} {w : PPSet}

/-- Right side of Lemma 11.5 in type B, with the printed value of δ in (11.10). -/
def printedTwist (dp : DualPart) (τ : PBP) (w : PPSet) : ACResult :=
  let j := τ.paperGammaTau + 1
  let p := τ.paperTailSignature.1
  let q := τ.paperTailSignature.2
  let L := τ.twiceCycle w
  if row dp 3 < row dp 2 then
    atExponent (L.pre w.epsilon) j (standardParameter dp.tail .M) p q τ.epsilon
  else
    L.truncPlus.atExponent j 0 p (q - 1) τ.epsilon ++
    L.truncMinus.atExponent j 0 (p - 1) q τ.epsilon

theorem printedTwist_eq (h : OrbitInput dp (bdLabel true)) (t : BDParam dp true τ w) :
    (printedTwist dp τ w).realize = Finsupp.mapDomain ILS.extraPoint (τ.cycle w).realize := by
  unfold printedTwist
  dsimp only
  split
  · rw [atExponent_succ, realize_extra, lemma_11_5_a_integral h t (by assumption)]
    rfl
  · next hn =>
    have hs := row_le dp (show 2 ≤ 3 by decide)
    rw [atExponent_succ, atExponent_succ, realize_append, realize_extra, realize_extra,
      lemma_11_5_b_integral h (.inl rfl) t (le_antisymm (le_of_not_gt hn) hs),
      Finsupp.mapDomain_add]
    rfl

/-- The unmarked signed cycle cannot detect the wrong exponent. -/
theorem printedTwist_forget (h : OrbitInput dp (bdLabel true)) (t : BDParam dp true τ w) :
    Finsupp.mapDomain ILS.MarkedPoint.forget (printedTwist dp τ w).realize =
      Finsupp.mapDomain ILS.MarkedPoint.forget (τ.cycle w).realize := by
  rw [printedTwist_eq h t, ← Finsupp.mapDomain_comp]
  exact congrArg (fun f ↦ Finsupp.mapDomain f (τ.cycle w).realize)
    (funext ILS.extra_forget)

/-- Equality for even one input forces the entire row condition on the dual orbit. -/
theorem printedTwist_iff (h : OrbitInput dp (bdLabel true)) (t : BDParam dp true τ w) :
    (printedTwist dp τ w).realize = (τ.cycle w).realize ↔
      ∃ ys : DualPart, dp.tail = ys.flatMap fun y ↦ [y,y,y,y] := by
  rw [printedTwist_eq h t, extra_cycle_iff (h.of_ordinary t.type.symm) t.mem,
    bvCols_of_ordinary t.type]
  exact noThirdRows_bv_iff h

theorem printedTwist_iff_rows (h : OrbitInput dp (bdLabel true)) (t : BDParam dp true τ w) :
    (printedTwist dp τ w).realize = (τ.cycle w).realize ↔
      ∀ j : ℕ, row dp (4*j+2) = row dp (4*j+5) :=
  (printedTwist_iff h t).trans ((noThirdRows_bv_iff h).symm.trans (noThirdRows_bv_iff_rows h))

/-- Any strict drop within a block separates the two marked supports completely. -/
theorem printedTwist_disjoint (h : OrbitInput dp (bdLabel true)) (t : BDParam dp true τ w)
    (hd : ∃ j : ℕ, row dp (4*j+5) < row dp (4*j+2)) :
    Disjoint (τ.cycle w).realize.support (printedTwist dp τ w).realize.support := by
  rw [printedTwist_eq h t]
  apply extra_disjoint (h.of_ordinary t.type.symm) t.mem
  rw [bvCols_of_ordinary t.type]
  exact (not_noThirdRows_bv_iff h).mpr hd

theorem printedTwist_strict (h : OrbitInput dp (bdLabel true)) (t : BDParam dp true τ w)
    (hlt : row dp 3 < row dp 2) :
    (printedTwist dp τ w).realize ≠ (τ.cycle w).realize := by
  intro he
  have hx : row dp 2 = row dp 5 := (printedTwist_iff_rows h t).mp he 0
  exact (not_lt_of_ge (hx.le.trans (row_le dp (show 3 ≤ 5 by decide)))) hlt

end DualPart
