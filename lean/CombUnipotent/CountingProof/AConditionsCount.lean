import CombUnipotent.CountingProof.AConditionsRank

/-! # Validated type A counts

The domain tests concern the actual input partition and group. A compatible
unitary signature is allowed even when it fails relevance. In that case
the program returns zero without enumerating any signed diagrams.
-/

namespace BMSZ.TypeA
open Orbit
open DualPart.Iteration (evenRowSum)

variable {xs : DualPart} {q cv : Bool} {z : Signs} {n : ℕ}

/-- The supplied rows must be the nonzero rows in decreasing order. -/
def ValidRows (xs : DualPart) : Prop := xs.SortedGE ∧ ∀ x ∈ xs, 0 < x

instance (xs : DualPart) : Decidable (ValidRows xs) := by
  unfold ValidRows
  infer_instance

/-- True selects GL over the quaternions, whose complex rank must be even. -/
def GLInput (q : Bool) (xs : DualPart) : Prop :=
  ValidRows xs ∧ (q = true → xs.sum % 2 = 0)

instance (q : Bool) (xs : DualPart) : Decidable (GLInput q xs) := by
  unfold GLInput
  infer_instance

/-- The unitary cover in odd rank belongs to the domain of the count. -/
def UInput (xs : DualPart) (z : Signs) : Prop :=
  ValidRows xs ∧ z.1 + z.2 = xs.sum

instance (xs : DualPart) (z : Signs) : Decidable (UInput xs z) := by
  unfold UInput
  infer_instance

def GLPaint (q : Bool) (xs : DualPart) (hs : xs.SortedGE) : Type :=
  if q then AH (diagram xs hs) else AR (diagram xs hs)

/-- The right side of Theorem 2.15, including the empty family in the
absence of a doubled bad part. -/
def UPaint (cv : Bool) (xs : DualPart) (hs : xs.SortedGE) (z : Signs) : Type :=
  let p := required cv xs
  if Paired xs p then
    Shifted (diagram (parityRows xs p) (parityRows_sorted hs p)) (halfOther xs p).sum z
  else Empty

theorem card_UPaint (hv : ValidRows xs) (cv : Bool) (z : Signs) :
    unitaryCount cv xs z = Nat.card (UPaint cv xs hv.1 z) := by
  dsimp only [UPaint]
  split
  · next hb => exact thm_2_15 hv.1 hv.2 (hb.split hv.1) z
  · next hb => simp [no_split hv.1 (mt (split_iff hv.1 _).mp hb)]

/-- Formulas (7.8) and (7.9) with one factor per distinct positive
row length, independently of its size. -/
def generalLinearCount (q : Bool) (xs : DualPart) : ℕ :=
  if q then if ∀ k ∈ xs, k % 2 = 0 then 1 else 0
  else (xs.dedup.map fun d ↦ xs.count d + 1).prod

theorem card_GLPaint (hv : ValidRows xs) (q : Bool) :
    generalLinearCount q xs = Nat.card (GLPaint q xs hv.1) := by
  cases q with
  | true => exact (eq_7_9 hv.1).symm
  | false =>
    change _ = Nat.card (AR (diagram xs hv.1))
    rw [eq_7_8 hv.1 le_rfl]
    exact Counting.glProduct_eq hv.1 hv.2 .B

/-- Reject a malformed diagram or a nonexistent quaternionic rank. -/
def generalLinearCount? (q : Bool) (xs : DualPart) : Option ℕ :=
  if GLInput q xs then some (generalLinearCount q xs) else none

theorem generalLinearCount?_spec :
    generalLinearCount? q xs = some n ↔
      ∃ h : GLInput q xs, Nat.card (GLPaint q xs h.1.1) = n := by
  unfold generalLinearCount?
  split
  · next h =>
    rw [Option.some.injEq,card_GLPaint h.1]
    exact ⟨fun he ↦ ⟨h,he⟩,fun ⟨_,he⟩ ↦ he⟩
  · next h => simp [h]

theorem generalLinearCount?_none :
    generalLinearCount? q xs = none ↔ ¬GLInput q xs := by
  simp [generalLinearCount?]

theorem generalLinearCount?_positive :
    (∃ n, generalLinearCount? q xs = some n ∧ 0 < n) ↔
      GLInput q xs ∧ (q = true → ∀ d ∈ xs, d % 2 = 0) := by
  unfold generalLinearCount?
  by_cases h : GLInput q xs
  · cases q
    · have hprod : 0 < (xs.dedup.map fun d ↦ xs.count d + 1).prod := by
        apply List.prod_pos
        intro d hd
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
        exact Nat.succ_pos _
      simp [h,generalLinearCount,hprod]
    · simp [h,generalLinearCount]
      split <;> simp_all
  · simp [h]

/-- Return zero for an irrelevant signature before evaluating the list.
Only a malformed diagram or incorrect total dimension produces none. -/
def unitaryCount? (cv : Bool) (xs : DualPart) (z : Signs) : Option ℕ :=
  if UInput xs z then
    some (if URelevant cv xs z then unitaryCount cv xs z else 0)
  else none

theorem unitaryCount?_valid (h : UInput xs z) (cv : Bool) :
    unitaryCount? cv xs z = some (unitaryCount cv xs z) := by
  by_cases hr : URelevant cv xs z
  · simp [unitaryCount?,h,hr]
  · simp [unitaryCount?,h,hr,unitary_zero_of_irrelevant h.1.1 hr]

theorem unitaryCount?_spec :
    unitaryCount? cv xs z = some n ↔
      ∃ h : UInput xs z, Nat.card (UPaint cv xs h.1.1 z) = n := by
  by_cases h : UInput xs z
  · rw [unitaryCount?_valid h,Option.some.injEq,card_UPaint h.1]
    exact ⟨fun he ↦ ⟨h,he⟩,fun ⟨_,he⟩ ↦ he⟩
  · simp [unitaryCount?,h]

theorem unitaryCount?_none :
    unitaryCount? cv xs z = none ↔ ¬UInput xs z := by
  simp [unitaryCount?]

theorem unitaryCount?_positive :
    (∃ n, unitaryCount? cv xs z = some n ∧ 0 < n) ↔
      UInput xs z ∧ URelevant cv xs z ∧ Paired xs (required cv xs) ∧
      badSize cv xs / 2 + evenRowSum (parityRows xs (required cv xs)) ≤ min z.1 z.2 := by
  by_cases h : UInput xs z
  · simp [unitaryCount?_valid h,unitary_support_iff h.1.1,h,h.2]
  · simp [unitaryCount?,h]

theorem unitaryCount?_odd_cover (h : UInput xs z) (ho : xs.sum%2 = 1) :
    unitaryCount? true xs z = some 0 := by
  rw [unitaryCount?_valid h,thm_2_15_cover_odd h.1.1 ho]

end BMSZ.TypeA
