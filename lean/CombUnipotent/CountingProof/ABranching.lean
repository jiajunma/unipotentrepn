import CombUnipotent.CountingProof.ATower

/-! # The two branching factors for type A

Representation-theoretic multiplicity and injectivity statements enter
only as explicit hypotheses of the final implications.
-/

namespace BMSZ.TypeA
open Orbit

variable {xs g b : DualPart} {pq : Signs} {cv : Bool} {p : ℕ}

theorem Paired.other_sum (h : Paired xs p) (hs : xs.SortedGE) :
    (other xs p).sum = 2 * (halfOther xs p).sum := by
  have he := (halfPairs_perm _ (other_sorted hs p) (paired_count.mp h)).sum_eq
  rw [List.sum_append] at he
  change _ = 2 * (halfPairs (other xs p)).sum
  omega

/-- In (7.14) the sole possible painting consists entirely of dots and
the row lengths must be even. -/
theorem spherical_bad (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (p : ℕ) :
    Nat.card (AH (diagram (other xs p) (other_sorted hs p)).transpose) =
      if Paired xs p then 1 else 0 := by
  classical
  rw [card_quaternionic]
  simp only [YoungDiagram.colLen_transpose,lemma_7_6 hs hp]

/-- The multiplicity expression before the bad factor is evaluated. -/
noncomputable def branching (cv : Bool) (xs : DualPart) (hs : xs.SortedGE) (pq : Signs) :=
  let p := required cv xs
  let m := (other xs p).sum / 2
  let g := diagram (parityRows xs p) (parityRows_sorted hs p)
  let d := diagram (other xs p) (other_sorted hs p)
  if m ≤ pq.1 ∧ m ≤ pq.2 then Nat.card (AH d.transpose) * Nat.card (UnitFixed g (residual pq m))
  else 0

theorem branching_eq (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv : Bool) (pq : Signs) :
    branching cv xs hs pq = unitaryCount cv xs pq := by
  dsimp only [branching]
  rw [spherical_bad hs hp]
  by_cases he : Paired xs (required cv xs)
  · rw [ite_eq_left he,one_mul,he.other_sum hs,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h := he.split hs
    split
    · next hx =>
      rw [eq_7_15 hs h hx.1 hx.2,unitaryCount,unitary_good h.sortedG h.required_good,
        goodCount h.sortedG (h.positive hp).1]
    · next hx => exact (by_contra fun hn ↦ hx (test_2_7 hs h (Ne.symm hn)) : 0 = _)
  · simp [he,unitaryCount,unitaryList]

theorem branching_split (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    (h : Split xs (required cv xs) g b) (ha : b.sum ≤ pq.1) (hb : b.sum ≤ pq.2) :
    branching cv xs hs pq = Nat.card (UnitFixed (diagram g h.sortedG) (residual pq b.sum)) := by
  rw [branching_eq hs hp,eq_7_15 hs h ha hb,unitaryCount,
    unitary_good h.sortedG h.required_good,goodCount h.sortedG (h.positive hp).1]

theorem complete {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hi : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc⟩

/-- Counting Theorem 2.12 after the two representation inputs in §7.2. -/
theorem thm_2_12_real {U : Type*} [Finite U] (hs : xs.SortedGE)
    (ind : AR (diagram xs hs) → U) (inj : Function.Injective ind)
    (coh : Nat.card U =
      Nat.card (AR (diagram (parityRows xs (xs.sum%2)) (parityRows_sorted hs _))) *
      Nat.card (AR (diagram (other xs (xs.sum%2)) (other_sorted hs _)))) :
    Function.Bijective ind :=
  complete inj ((prop_7_4_real hs _).trans coh.symm)

theorem thm_2_12_quaternionic {U : Type*} [Finite U] (hs : xs.SortedGE)
    (ind : AH (diagram xs hs) → U) (inj : Function.Injective ind)
    (coh : Nat.card U =
      Nat.card (AH (diagram (parityRows xs (xs.sum%2)) (parityRows_sorted hs _))) *
      Nat.card (AH (diagram (other xs (xs.sum%2)) (other_sorted hs _)))) :
    Function.Bijective ind :=
  complete inj ((prop_7_4_quaternionic hs _).trans coh.symm)

/-- Counting (2.8). The Barbasch wavefront calculation is used only
for injectivity. The domain has the known good-parity count. -/
theorem thm_2_16 {Ug U : Type*} [Finite Ug] [Finite U]
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (h : Split xs (required cv xs) g b)
    (ha : b.sum ≤ pq.1) (hb : b.sum ≤ pq.2)
    (ind : Ug → U) (inj : Function.Injective ind)
    (good : Nat.card Ug = Nat.card (UnitFixed (diagram g h.sortedG) (residual pq b.sum)))
    (coh : Nat.card U = branching cv xs hs pq) : Function.Bijective ind :=
  complete inj (good.trans (coh.trans (branching_split hs hp h ha hb)).symm)

/-- The induction for Construction Theorem 12.5 needs no further
counting argument once the theta construction separates the towers. -/
theorem thm_12_5 {U : Type*} [Finite U]
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hg : Good cv xs) (pq : Signs)
    (theta : UnitFixed (diagram xs hs) pq → U)
    (sep : ∀ u v, theta u = theta v →
      (pupFixed hs hp hg pq u).tower = (pupFixed hs hp hg pq v).tower)
    (coh : Nat.card U = branching cv xs hs pq) : Function.Bijective theta := by
  obtain ⟨hi,hc⟩ := thm_12_5_indices hs hp hg pq
  exact complete (fun {u v} he ↦ hi (sep u v he))
    (hc.trans (coh.trans (branching_eq hs hp cv pq)).symm)

end BMSZ.TypeA
