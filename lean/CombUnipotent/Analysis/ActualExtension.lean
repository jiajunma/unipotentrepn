import CombUnipotent.Analysis.ActualMargins

/-!
# Restriction at a signed wall of the split D chamber

The sign of the last split D coordinate is allowed to be negative.
After increasing the rank this sign no longer belongs to a final
coordinate. Use the absolute values before appending zeros.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity Real

variable {n m : ℕ} {c b ν μ : ℝ}

def unsigned (t : Coord n) : Coord n := fun i ↦ |t i|

@[simp] theorem mass_unsigned (t : Coord n) : mass (unsigned t) = mass t := by
  simp [unsigned,mass]

@[simp] theorem moment_unsigned (t : Coord n) : moment (unsigned t) = moment t := by
  simp [unsigned,moment]

@[simp] theorem psi_unsigned (c : ℝ) (t : Coord n) : psi c (unsigned t) = psi c t := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have he : |t i| / 2 = |t i / 2| := by rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [unsigned,he,cosh_abs]

@[simp] theorem psi_pad (c : ℝ) (m : ℕ) (t : Coord n) : psi c (pad m t) = psi c t := by
  simp [psi,pad,Fin.prod_univ_add]

@[simp] theorem poly_unsigned (k : ℕ) (t : Coord n) :
    invariantPoly k (unsigned t) = invariantPoly k t := by
  simp [invariantPoly,unsigned]

/-- Untouched signs, with the rank bound supplying all new zero coordinates. -/
def extend (_h : n ≤ m) (t : Coord n) : Coord m := fun i ↦
  if hi : i.val < n then t ⟨i.val,hi⟩ else 0

/-- The sign-safe choice of ambient coordinates. -/
def embed (h : n ≤ m) (t : Coord n) : Coord m := extend h (unsigned t)

theorem extend_pad (h : n ≤ n+m) (t : Coord n) : extend h t = pad m t := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [extend,pad]
  · simp [extend,pad]

theorem embed_pad (h : n ≤ n+m) (t : Coord n) : embed h t = pad m (unsigned t) :=
  extend_pad h _

theorem embed_unsigned (h : n ≤ m) (t : Coord n) : embed h t = unsigned (extend h t) := by
  funext i
  unfold embed unsigned extend
  split <;> simp

@[simp] theorem mass_embed (h : n ≤ m) (t : Coord n) : mass (embed h t) = mass t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_pad,mass_pad,mass_unsigned]

@[simp] theorem moment_embed (h : n ≤ m) (t : Coord n) : moment (embed h t) = moment t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_pad,moment_pad,moment_unsigned]

@[simp] theorem psi_embed (c : ℝ) (h : n ≤ m) (t : Coord n) :
    psi c (embed h t) = psi c t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_pad,psi_pad,psi_unsigned]

@[simp] theorem poly_embed (k : ℕ) (h : n ≤ m) (t : Coord n) :
    invariantPoly k (embed h t) = invariantPoly k t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_pad]
  simp [invariantPoly,pad,Fin.sum_univ_add,unsigned]

theorem continuous_embed (h : n ≤ m) : Continuous (embed h) := by
  apply continuous_pi
  intro i
  simp only [embed,extend,unsigned]
  split <;> fun_prop

variable {s o : Signature} {t : Coord s.rank}

theorem embed_chamber (h : s.rank ≤ o.rank) (ht : t ∈ s.chamber) :
    embed h t ∈ o.chamber := by
  have hnn (i : Fin o.rank) : 0 ≤ embed h t i := by
    unfold embed extend unsigned
    split <;> simp
  refine ⟨?_,fun i ↦ .inl (hnn i)⟩
  intro i j hij
  rw [abs_of_nonneg (hnn _)]
  by_cases h' : j.val < s.rank
  · have hi : i.val < s.rank := lt_trans hij h'
    have hl := ht.1 ⟨i.val,hi⟩ ⟨j.val,h'⟩ hij
    simp only [embed,extend,unsigned,dite_eq_left hi,dite_eq_left h']
    exact hl.trans (le_abs_self _)
  · have he : embed h t j = 0 := by simp [embed,extend,h']
    rw [he]
    exact hnn i

/-- Any negative source coordinate prevents plain zero extension from
landing in the ambient chamber as soon as the rank increases. -/
theorem signed_obstruction (h : s.rank < o.rank) (i : Fin s.rank) (hi : t i < 0) :
    extend h.le t ∉ o.chamber := by
  intro ht
  have hl := ht.1 ⟨i.val,lt_trans i.isLt h⟩ ⟨s.rank,h⟩ i.isLt
  have hn := (abs_nonneg _).trans hl
  exact hi.not_ge (by simpa [extend] using hn)

theorem extend_chamber_iff (h : s.rank < o.rank) (ht : t ∈ s.chamber) :
    extend h.le t ∈ o.chamber ↔ ∀ i, 0 ≤ t i := by
  constructor
  · intro he i
    exact not_lt.mp (fun hi ↦ signed_obstruction h i hi he)
  · intro hn
    have he : unsigned t = t := funext (fun i ↦ abs_of_nonneg (hn i))
    simpa only [embed,he] using embed_chamber h.le ht

/-- Sign symmetrization of the auxiliary functions gives data for
the original padding API even when the raw tuple leaves the chamber. -/
def hc_unsigned {Ξ : Coord n → ℝ} (H : HC (c/2) b ν Ξ) :
    HC (c/2) b ν (Ξ ∘ unsigned) where
  pos t := H.pos _
  C := H.C
  hC := H.hC
  k := H.k
  upper t := by simpa [rho,poly] using H.upper (unsigned t)
  lower t := by simpa [rho] using H.lower (unsigned t)

theorem bounded_unsigned {Ξ W : Coord n → ℝ} (h : IsBounded c μ Ξ W) :
    IsBounded c μ (Ξ ∘ unsigned) (W ∘ unsigned) := by
  obtain ⟨A,k,hA,h⟩ := h
  exact ⟨A,k,hA,fun t ↦ by simpa using h (unsigned t)⟩

end BMSZ.Analysis.ActualExtension
