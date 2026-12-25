import CombUnipotent.CountingProof.WeylRanks

/-!
# Counting Lemma 8.4 and the metaplectic summation in §8.4

For a label on the even signed permutation group, its lifts to the
full signed permutation group are indexed by orderings of its pair.
Here we compute these orderings and the resulting painting indices.
-/

namespace DualPart.Weyl
open BMSZ.Orbit

variable {xs : DualPart} {p : Pair} {w : PPSet}

abbrev Orderings (a : Sym2 YoungDiagram) := {q : Pair // forgetOrder q = a}

def order (p : Pair) (b : Bool) : Orderings (forgetOrder p) :=
  if b then ⟨p.swap,Sym2.eq_swap⟩ else ⟨p,rfl⟩

theorem order_surj (p : Pair) : Function.Surjective (order p) := by
  rintro ⟨q,hq⟩
  rcases same_unordered.mp hq with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem order_diag (h : p.1 = p.2) : Nat.card (Orderings (forgetOrder p)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨order p false⟩⟩
  have ht : p = p.swap := Prod.ext h h.symm
  intro a b
  obtain ⟨i,rfl⟩ := order_surj p a
  obtain ⟨j,rfl⟩ := order_surj p b
  apply Subtype.ext
  cases i <;> cases j <;> first | rfl | exact ht | exact ht.symm

noncomputable def twoOrders (h : p.1 ≠ p.2) : Bool ≃ Orderings (forgetOrder p) :=
  Equiv.ofBijective (order p) ⟨by
    intro i j he
    have ht := congrArg (fun x : Orderings (forgetOrder p) ↦ x.val.1) he
    cases i <;> cases j <;> first | rfl | exact (h ht).elim | exact (h ht.symm).elim,
    order_surj p⟩

theorem order_off_diag (h : p.1 ≠ p.2) : Nat.card (Orderings (forgetOrder p)) = 2 := by
  rw [Nat.card_congr (twoOrders h).symm,Nat.card_eq_fintype_card,Fintype.card_bool]

theorem lemma_8_4_M (h : OrbitInput xs .M) (hw : w ∈ selections xs .M) :
    Nat.card (Orderings (forgetOrder (shapes xs .M w))) =
      if primitivePairs xs .M = ∅ then 1 else 2 := by
  split
  · next he => exact order_diag ((diagonal_M h.parity hw).mpr he)
  · next he => exact order_off_diag (mt (diagonal_M h.parity hw).mp he)

theorem lemma_8_4_D (h : OrbitInput xs .D) (hw : w ∈ selections xs .D) :
    Nat.card (Orderings (forgetOrder (shapes xs .D w))) = if xs.sum / 2 = 0 then 1 else 2 := by
  by_cases hn : xs = []
  · subst xs
    rw [ite_eq_left (by decide)]
    apply order_diag
    have he : w = ∅ := by simpa [selections,primitivePairs,regular] using hw
    subst w
    have hs := shapes_dimension h hw
    simp [YoungDiagram.card,orbitDim,oddDimension] at hs
    exact YoungDiagram.ext (hs.1.trans hs.2.symm)
  · have hi := left_higher_D h hn w w
    have he : (shapes xs .D w).1 ≠ (shapes xs .D w).2 :=
      fun he ↦ by rw [he] at hi; omega
    have ht := shapes_dimension h hw
    have hs : 0 < xs.sum := by
      cases xs with
      | nil => contradiction
      | cons x l => rw [List.sum_cons]; exact Nat.add_pos_left h.head_pos _
    rw [show oddDimension .D = 0 from rfl,orbitDim] at ht
    rw [ite_eq_right (by omega)]
    exact order_off_diag he

/-- The two-level index, first an unordered label, then a lift of it. -/
abbrev Induced (xs : DualPart) := Σ a : Classes xs, Orderings a.val

def inductionIndex (u : Selected xs .M) : Induced xs :=
  ⟨⟨imageM xs u,u,rfl⟩,⟨shapes xs .M u.val,rfl⟩⟩

theorem induced_ext {t t' : Induced xs} (h : t.2.val = t'.2.val) : t = t' := by
  obtain ⟨⟨a,ha⟩,p,hp⟩ := t
  obtain ⟨⟨b,hb⟩,q,hq⟩ := t'
  change p = q at h
  subst q
  change forgetOrder p = a at hp
  change forgetOrder p = b at hq
  subst a b
  rfl

theorem induction_bijective (h : GoodParity xs .M) :
    Function.Bijective (inductionIndex (xs := xs)) := by
  constructor
  · intro u v he
    exact Subtype.ext ((ordered_iff u.prop v.prop).mp (congrArg (fun t : Induced xs ↦ t.2.val) he))
  · intro t
    obtain ⟨u,hu⟩ := t.1.prop
    have he : forgetOrder t.2.val = forgetOrder (shapes xs .M u.val) := t.2.prop.trans hu.symm
    rcases same_unordered.mp he with he|he
    · exact ⟨u,induced_ext he.symm⟩
    · exact ⟨opposite u,induced_ext ((complement_swap h u.val).trans he.symm)⟩

noncomputable def inductionEquiv (h : GoodParity xs .M) : Selected xs .M ≃ Induced xs :=
  Equiv.ofBijective _ (induction_bijective h)

/-- One selected painting for each painting of each lifted label.
This reindexing also works for a single signature or a single tail class. -/
noncomputable def regroup (h : GoodParity xs .M) (F : Pair → Type*) :
    (Σ u : Selected xs .M, F (shapes xs .M u.val)) ≃
    (Σ a : Classes xs, Σ p : Orderings a.val, F p.val) :=
  (Equiv.sigmaCongrLeft (β := fun t : Induced xs ↦ F t.2.val) (inductionEquiv h)).trans
    (Equiv.sigmaAssoc (fun (a : Classes xs) (p : Orderings a.val) ↦ F p.val))

abbrev LiftPaint (xs : DualPart) (z : Signs) :=
  Σ a : Classes xs, Σ p : Orderings a.val, {t : PBPSet .M p.val.1 p.val.2 // t.val.signature = z}

theorem lifted_paintings (h : GoodParity xs .M) (z : Signs) :
    Nat.card (LiftPaint xs z) =
      2 ^ (primitivePairs xs .M).card * SignatureCounts.coeff (signatureTerms xs .M ∅) z := by
  let F (p : Pair) := {t : PBPSet .M p.1 p.2 // t.val.signature = z}
  let e : (Σ u : Selected xs .M, F (shapes xs .M u.val)) ≃ FixedFamily xs .M z :=
    { toFun := fun ⟨u,t⟩ ↦ ⟨⟨u,t.val⟩,t.prop⟩
      invFun := fun t ↦ ⟨t.val.1,⟨t.val.2,t.prop⟩⟩
      left_inv := by rintro ⟨u,t⟩; rfl
      right_inv := by rintro ⟨⟨u,t⟩,ht⟩; rfl }
  exact (Nat.card_congr ((regroup h F).symm.trans e)).trans
    ((card_fixed_family h z).trans (countGood_eq h z))

end DualPart.Weyl
