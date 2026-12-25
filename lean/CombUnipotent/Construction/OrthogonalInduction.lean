import CombUnipotent.Construction.Clifford

/-!
# The two induction diagrams in Construction §12.1

We allow unrelated types of irreducibles on all four corners. The lower
horizontal arrow is the one from Counting Theorem 2.20.
-/

namespace BMSZ.Construction.Clifford
variable {O S G R H : Type*} {c : Clifford O S} {g : Clifford G R}

/-- The normalizing element centralizes the GL factor. -/
def Normalizes (c : Clifford O S) (g : Clifford G R) (lower : H × R → S) :=
  ∀ a y, c.conj (lower (a,y)) = lower (a,g.conj y)

theorem free_of_lower {lower : H × R → S} (hs : Function.Surjective lower)
    (hn : Normalizes c g lower) (hg : ∀ x, g.det x ≠ x) :
    ∀ x, c.det x ≠ x := by
  rw [c.free_iff]
  intro y
  obtain ⟨⟨a,u⟩,rfl⟩ := hs y
  rw [hn,g.free_iff.mp hg]

/-- The nonempty good-part case of Proposition 12.1. The required
numerical identity concerns only the good part. -/
theorem prop_12_1_good [Finite R] {lower : H × R → S} (hs : Function.Surjective lower)
    (hn : Normalizes c g lower) (hc : Nat.card G = 2 * Nat.card R) :
    ∀ x, c.det x ≠ x :=
  free_of_lower hs hn (g.saturated.mp hc)

/-- Compatibility of parabolic induction with restriction and twisting.
The equation with determinant is separate from the commutative square. -/
structure Square (c : Clifford O S) (g : Clifford G R)
    (lower : H × R → S) (upper : H × G → O) : Prop where
  restriction : ∀ a {x y}, g.lies x y → c.lies (upper (a,x)) (lower (a,y))
  twist : ∀ a x, upper (a,g.det x) = c.det (upper (a,x))

variable {lower : H × R → S} {upper : H × G → O}

theorem Square.surjective (sq : Square c g lower upper) (hs : Function.Surjective lower) :
    Function.Surjective upper := by
  intro x
  obtain ⟨y,hy⟩ := c.below x
  obtain ⟨⟨a,z⟩,rfl⟩ := hs y
  obtain ⟨w,hw⟩ := g.above z
  rcases (c.induction (sq.restriction a hw) x).mp hy with he|he
  · exact ⟨(a,w),he.symm⟩
  · exact ⟨(a,g.det w),(sq.twist a w).trans he.symm⟩

theorem Square.injective (sq : Square c g lower upper) (hi : Function.Injective lower)
    (hf : ∀ x, c.det x ≠ x) : Function.Injective upper := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  obtain ⟨u,hu⟩ := g.below x
  obtain ⟨v,hv⟩ := g.below y
  have h := c.unique_below hf (sq.restriction a hu) (he.symm ▸ sq.restriction b hv)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hi h)
  rcases (g.induction hu y).mp hv with rfl|rfl
  · rfl
  · exact (hf _ ((sq.twist a x).symm.trans he.symm)).elim

/-- Theorem 2.3 for O with nonempty good part. -/
theorem thm_2_3_good [Finite R] (hb : Function.Bijective lower)
    (hn : Normalizes c g lower) (hc : Nat.card G = 2 * Nat.card R)
    (sq : Square c g lower upper) : Function.Bijective upper :=
  ⟨sq.injective hb.1 (prop_12_1_good hb.2 hn hc),sq.surjective hb.2⟩

/-- Theorem 2.3 when the two orientations of SO are interchanged.
The hypothesis on the arrows is transitivity of induction. -/
theorem thm_2_3_bad (d : c.Oriented) {indSO : H → {y // d.first y}} {indO : H → O}
    (hb : Function.Bijective indSO) (h : ∀ a, c.lies (indO a) (indSO a).val) :
    Function.Bijective indO := by
  have he : indO = d.packetEquiv ∘ indSO := by
    funext a
    exact d.unique_above (h a) (c.lies_lift (indSO a).val)
  rw [he]
  exact d.packetEquiv.bijective.comp hb

/-- For the quaternionic form with very even dual partition the
second packet is empty. -/
theorem thm_2_3_bad_star {T : Type*} [IsEmpty T] {ind : H → S}
    (hb : Function.Bijective ind) :
    Function.Bijective (fun a ↦ (Sum.inl (ind a) : S ⊕ T)) := by
  constructor
  · exact fun _ _ he ↦ hb.1 (Sum.inl.inj he)
  · rintro (y|y)
    · obtain ⟨a,rfl⟩ := hb.2 y
      exact ⟨a,rfl⟩
    · exact isEmptyElim y

end BMSZ.Construction.Clifford
