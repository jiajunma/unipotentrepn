import CombUnipotent.CountingProof.ABranching

/-!
# The index two argument for orthogonal groups

Only the constituent rules of Clifford theory are inputs. In particular we
do not assume that restriction is always irreducible, that a determinant
twist is free, or that induction from a chosen orientation is bijective.
-/

namespace BMSZ.Construction

/-- The constituent relation between irreducibles of the full group
and of the subgroup of index two. -/
structure Clifford (O S : Type*) where
  lies : O → S → Prop
  det : O → O
  conj : S → S
  below : ∀ x, ∃ y, lies x y
  above : ∀ y, ∃ x, lies x y
  restriction : ∀ {x y}, lies x y → ∀ z, lies x z ↔ z = y ∨ z = conj y
  induction : ∀ {x y}, lies x y → ∀ w, lies w y ↔ w = x ∨ w = det x
  split : ∀ {x y}, lies x y → (det x = x ↔ conj y ≠ y)

namespace Clifford
variable {O S : Type*} (c : Clifford O S)

noncomputable def lift (y : S) : O := (c.above y).choose
theorem lies_lift (y : S) : c.lies (c.lift y) y := (c.above y).choose_spec

theorem lies_det {x : O} {y : S} (h : c.lies x y) : c.lies (c.det x) y :=
  (c.induction h _).mpr (.inr rfl)

theorem lies_conj {x : O} {y : S} (h : c.lies x y) : c.lies x (c.conj y) :=
  (c.restriction h _).mpr (.inr rfl)

theorem det_involutive : Function.Involutive c.det := by
  intro x
  obtain ⟨y,h⟩ := c.below x
  rcases (c.induction (c.lies_det h) x).mp h with he|he
  · rw [← he,← he]
  · exact he.symm

theorem conj_involutive : Function.Involutive c.conj := by
  intro y
  obtain ⟨x,h⟩ := c.above y
  rcases (c.restriction (c.lies_conj h) y).mp h with he|he
  · rw [← he,← he]
  · exact he.symm

/-- The possible extensions, allowing coincidences. -/
noncomputable def extension (a : S × Bool) : O :=
  if a.2 then c.det (c.lift a.1) else c.lift a.1

theorem extension_lies (a : S × Bool) : c.lies (c.extension a) a.1 := by
  unfold extension
  split
  · exact c.lies_det (c.lies_lift _)
  · exact c.lies_lift _

theorem extension_surjective : Function.Surjective c.extension := by
  intro x
  obtain ⟨y,h⟩ := c.below x
  rcases (c.induction (c.lies_lift y) x).mp h with he|he
  · exact ⟨(y,false),he.symm⟩
  · exact ⟨(y,true),he.symm⟩

include c in
/-- The possible defect in (3.9) is precisely reducible restriction. -/
theorem upper [Finite S] : Nat.card O ≤ 2 * Nat.card S := by
  have h := Nat.card_le_card_of_surjective _ c.extension_surjective
  rwa [Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],mul_comm] at h

theorem free_iff :
    (∀ x, c.det x ≠ x) ↔ ∀ y, c.conj y = y := by
  constructor
  · intro hf y
    exact by_contra fun h ↦ hf _ ((c.split (c.lies_lift y)).mpr h)
  · intro hf x hx
    obtain ⟨y,h⟩ := c.below x
    exact (c.split h).mp hx (hf y)

theorem unique_below (hf : ∀ x, c.det x ≠ x) {x : O} {y z : S}
    (hy : c.lies x y) (hz : c.lies x z) : y = z := by
  rcases (c.restriction hy z).mp hz with he|he
  · exact he.symm
  · exact (he.trans (c.free_iff.mp hf y)).symm

theorem extension_bijective (hf : ∀ x, c.det x ≠ x) :
    Function.Bijective c.extension := by
  refine ⟨?_,c.extension_surjective⟩
  rintro ⟨y,i⟩ ⟨z,j⟩ he
  have h : y = z :=
    c.unique_below hf (c.extension_lies (y,i)) (he.symm ▸ c.extension_lies (z,j))
  subst z
  cases i <;> cases j
  · rfl
  · exact (hf _ he.symm).elim
  · exact (hf _ he).elim
  · rfl

/-- Equality at the good factor forces conjugation invariance in §12.1. -/
theorem saturated [Finite S] :
    Nat.card O = 2 * Nat.card S ↔ ∀ x, c.det x ≠ x := by
  have hc : Nat.card (S × Bool) = 2 * Nat.card S := by
    rw [Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],mul_comm]
  constructor
  · intro he
    have hb := (Nat.bijective_iff_surjective_and_card c.extension).mpr
      ⟨c.extension_surjective,hc.trans he.symm⟩
    rw [c.free_iff]
    intro y
    by_contra hn
    have hd := (c.split (c.lies_lift y)).mpr hn
    have eq : (y,true) = (y,false) := hb.1 hd
    simp at eq
  · intro hf
    exact (Nat.card_eq_of_bijective _ (c.extension_bijective hf)).symm.trans hc

/-- The two disjoint packets in (12.1) are interchanged by conjugation. -/
structure Oriented where
  first : S → Prop
  swap : ∀ y, first (c.conj y) ↔ ¬first y

namespace Oriented
variable {c} (d : c.Oriented)
include d

theorem moves (y : S) : c.conj y ≠ y := by
  intro he
  have := d.swap y
  rw [he] at this
  exact iff_not_self this

/-- The bad-parity implication of Proposition 12.1. -/
theorem fixed (x : O) : c.det x = x := by
  obtain ⟨y,h⟩ := c.below x
  exact (c.split h).mpr (d.moves y)

theorem unique_above {x w : O} {y : S} (hx : c.lies x y) (hw : c.lies w y) : x = w := by
  rcases (c.induction hx w).mp hw with he|he
  · exact he.symm
  · exact (he.trans (d.fixed x)).symm

theorem unique_first {x : O} {y z : S} (hy : c.lies x y) (hz : c.lies x z)
    (fy : d.first y) (fz : d.first z) : y = z := by
  rcases (c.restriction hy z).mp hz with he|he
  · exact he.symm
  · exact ((d.swap y).mp (he ▸ fz) fy).elim

theorem exists_first (x : O) : ∃ y : {y // d.first y}, c.lies x y.val := by
  obtain ⟨y,h⟩ := c.below x
  by_cases hy : d.first y
  · exact ⟨⟨y,hy⟩,h⟩
  · exact ⟨⟨_,(d.swap y).mpr hy⟩,c.lies_conj h⟩

/-- Only one of the two SO packets is to be counted for O. -/
theorem first_bijective (f : {y // d.first y} → O) (hf : ∀ y, c.lies (f y) y.val) :
    Function.Bijective f := by
  constructor
  · intro y z he
    exact Subtype.ext (d.unique_first (hf y) (he.symm ▸ hf z) y.property z.property)
  · intro x
    obtain ⟨y,h⟩ := d.exists_first x
    exact ⟨y,d.unique_above (hf y) h⟩

noncomputable def packetEquiv : {y // d.first y} ≃ O :=
  Equiv.ofBijective (fun y ↦ c.lift y.val) (d.first_bijective _ fun y ↦ c.lies_lift y.val)

end Oriented
end Clifford
end BMSZ.Construction
