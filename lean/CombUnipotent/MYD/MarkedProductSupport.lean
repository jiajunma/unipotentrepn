import CombUnipotent.MYD.MarkedProductFibre
import CombUnipotent.Orbit.RealClasses

/-! # Counts over a signed row function in Propositions 4.10 and 4.11

The underlying orbit is specified by its signed row function. Padding that
function with zero pairs changes neither its fibre nor the marking exponent.
-/

namespace BMSZ.MarkedCount
open Analysis (Kind)
open DualPart Orbit Orbit.SYD
open Construction (SimpleSupport Labels ordinaryCycle)
open Counting (root)

variable {γ : RootType} {dp xs : DualPart} {s : Kind} {z : Signs} {E D : SYD}
  {L : ILS.MarkedCycle}

private theorem bits_pad (γ : RootType) (E : SYD) : bits γ (hd E :: E.tail) = bits γ E := by
  cases E with
  | nil => simp [rowBits, bits]
  | cons a E => rfl

theorem bits_congr (γ : RootType) (hp : point E = point D) : bits γ E = bits γ D := by
  induction E generalizing D γ with
  | nil =>
    induction D generalizing γ with
    | nil => rfl
    | cons a D ih =>
      have ha : (0, 0) = a := point_head hp
      subst a
      have hi := ih γ.dualDescent (point_tail hp)
      rw [bits_cons, ← hi]
      simp [bits, rowBits]
  | cons a E ih =>
    rw [← bits_pad γ D, bits_cons, bits_cons, ← point_head hp, hd_cons,
      ih γ.dualDescent (point_tail hp)]

/-- Choose the exact width prescribed by the column list. -/
theorem normalize (ht : Typed s E) (hc : HasShape E xs) :
    ∃ D, Typed s D ∧ cols D = xs ∧ point D = point E := by
  induction xs generalizing E s with
  | nil =>
    exact ⟨[], trivial, rfl, (Quaternionic.point_of_no_rows (Quaternionic.shape_step.mp hc).1).symm⟩
  | cons x xs ih =>
    obtain ⟨hm, hh⟩ := Quaternionic.shape_step.mp hc
    obtain ⟨D, ht', hD, hp⟩ := ih ht.tail hh
    have he := (point_cons hp (hd E)).trans (point_pad E)
    refine ⟨hd E :: D, ⟨ht.head, ht'⟩, ?_, he⟩
    rw [cols, rows_congr he, hD, hm, first_cons]

theorem signed_rep (ht : Typed (ordinary γ) E) (hc : HasShape E xs) (hs : sig E = z) :
    ∃ D ∈ signedAt γ xs z, point D = point E := by
  obtain ⟨D, hv, hD, hp⟩ := normalize ht hc
  exact ⟨D, mem_signedAt.mpr ⟨hv, hD, (fc_sig_congr hp).2.trans hs⟩, hp⟩

theorem signed_bijOn (γ : RootType) (xs : DualPart) (z : Signs) :
    Set.BijOn point (↑(signedAt γ xs z) : Set SYD) (SignedAt (ordinary γ) xs z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E he
    obtain ⟨ht, hc, hs⟩ := mem_signedAt.mp he
    exact ⟨E, ht, fun _ ↦ by rw [hc], hs, rfl⟩
  · intro E he D hd hp
    exact eq_of_value ((mem_signedAt.mp he).2.1.trans (mem_signedAt.mp hd).2.1.symm)
      (congrArg Subtype.val hp)
  · rintro _ ⟨E, ht, hc, hs, rfl⟩
    exact signed_rep ht hc hs

theorem card_signedAt (γ : RootType) (xs : DualPart) (z : Signs) :
    Nat.card (SignedAt (ordinary γ) xs z) = (signedAt γ xs z).card := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (signed_bijOn γ xs z).bijective)]
  change Nat.card ↥(signedAt γ xs z) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The character count holds for every presentation of the signed orbit. -/
theorem card_above_shape (ht : Typed (ordinary γ) E) (hc : HasShape E xs) (hs : sig E = z) :
    Nat.card (Above γ xs z E) = 2 ^ bits γ E := by
  obtain ⟨D, hd, hp⟩ := signed_rep ht hc hs
  have hv : value D = value E := congrArg Subtype.val hp
  have he : Above γ xs z D = Above γ xs z E := by simp only [Above, HasSigned, hv]
  rw [← he, card_above hd, bits_congr γ hp]

/-- Proposition 4.10 bounds each individual cycle by the number of signed
orbits. The number of characters on those orbits does not enter this bound. -/
theorem support_bound (h : SimpleSupport dp γ z L) :
    L.support.card ≤ Nat.card (SignedAt (ordinary γ) (bvCols dp γ) z) := by
  classical
  have hs : L.support.image ILS.MarkedPoint.forget ⊆
      (signedAt γ (bvCols dp γ) z).image value := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, X, hX, hz, rfl⟩ := h.2.2 x hx
    have hc := (mem_diagrams.mp (mem_bv.mpr hX)).2
    exact Finset.mem_image.mpr ⟨X.unmark, unmark_mem (mem_fixed.mpr ⟨hX.valid, hc, hz⟩),
      (ILS.forget_marked X).symm⟩
  rw [card_signedAt, ← Finset.card_image_iff.mpr h.2.1]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem unique_mark (h : SimpleSupport dp γ z L) (he : HasSigned L E) :
    ∃! x, x ∈ L.support ∧ ILS.MarkedPoint.forget x = value E ∧ L x = 1 := by
  obtain ⟨x, hx, hu⟩ := he
  exact ⟨x, ⟨hx, hu, (h.2.2 x hx).1⟩, fun _ hy ↦ h.2.1 hy.1 hx (hy.2.1.trans hu.symm)⟩

/-- Restrict a bijection onto the marked fibre to the inverse image of one signed orbit. -/
theorem card_over_signed {α : Type*} {f : α → ILS.MarkedCycle}
    (hi : Function.Injective f) (hr : Set.range f = DiagramFibre dp γ z)
    (ht : Typed (ordinary γ) E) (hc : HasShape E (bvCols dp γ)) (hs : sig E = z) :
    Nat.card {t : α // HasSigned (f t) E} = 2 ^ bits γ E := by
  have hb : Set.BijOn f {t | HasSigned (f t) E} (Above γ (bvCols dp γ) z E) := by
    refine ⟨?_, hi.injOn, ?_⟩
    · intro t h
      refine ⟨?_, h⟩
      rw [fibre_bv, ← hr]
      exact ⟨t, rfl⟩
    · rintro L ⟨hL, he⟩
      rw [fibre_bv, ← hr] at hL
      obtain ⟨t, rfl⟩ := hL
      exact ⟨t, he, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb.bijective)).trans (card_above_shape ht hc hs)

/-- Proposition 4.11 over one signed orbit, with the determinant coordinate included. -/
theorem quasi_signed (h : OrbitInput dp (root s)) (hr : quaternionic s = false)
    (hq : Quasi dp (root s)) (ht : Typed s E) (hc : HasShape E (bvCols dp (root s)))
    (hs : sig E = z) :
    Nat.card {t : Labels dp s z // HasSigned (ordinaryCycle h hr z t) E} =
      2 ^ bits (root s) E := by
  obtain ⟨hi, he⟩ := Construction.quasi_labels h hr hq z
  exact card_over_signed hi he (by rwa [Construction.root_ordinary hr]) hc hs

/-- The bound on the literal output of the cycle algorithm, with no quasi hypothesis. -/
theorem prop_4_10_bound (h : OrbitInput dp γ) {τ : PBP} {w : PPSet}
    (ht : (τ, w) ∈ extended dp γ) :
    (τ.cycle w).realize.support.card ≤
      (signedAt γ (bvCols dp γ) τ.classicalSpace.gradingSignature).card := by
  rw [← card_signedAt]
  exact support_bound (dp := dp) (γ := γ) (prop_4_10 h ht)

section Orbits

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V}

/-- The unmarked enumeration also computes the number of real matrix classes. -/
theorem real_classes (hs : RowType C (ordinary γ) 0) (xs : DualPart) :
    Finite (RealClasses C xs) ∧
      Nat.card (RealClasses C xs) = (signedAt γ xs C.gradingSignature).card := by
  let e := RealClasses.classification hs xs
  have hf : (SignedAt (ordinary γ) xs C.gradingSignature).Finite :=
    (signed_bijOn γ xs _).finite_iff_finite.mp (Finset.finite_toSet _)
  have : Finite ↥(SignedAt (ordinary γ) xs C.gradingSignature) := hf
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans (card_signedAt _ _ _)⟩

theorem support_le_real_classes (hs : RowType C (ordinary γ) 0)
    (h : SimpleSupport dp γ C.gradingSignature L) :
    L.support.card ≤ Nat.card (RealClasses C (bvCols dp γ)) := by
  rw [Nat.card_congr (RealClasses.classification hs _)]
  exact support_bound h

end Orbits

/-- Transfer to a packet under the same representation-theoretic inputs as Theorem 5.3(b). -/
theorem packet_signed {U : Type*} [Finite U] {A : Type} (m : Construction.Howe A)
    (h : OrbitInput dp (root s)) (hr : quaternionic s = false) (hq : Quasi dp (root s))
    (hi : Construction.UpperInput U dp s z) (f : Labels dp s z → U) (incl : U → A)
    (hm : ∀ t, incl (f t) = m.ordinaryMap h hr z t)
    (ht : Typed s E) (hc : HasShape E (bvCols dp (root s))) (hs : sig E = z) :
    Nat.card {u : U // HasSigned (m.ac dp s z (incl u)) E} = 2 ^ bits (root s) E := by
  obtain ⟨hi, he⟩ := m.thm_5_3_b h hr hq hi f incl hm
  exact card_over_signed hi he (by rwa [Construction.root_ordinary hr]) hc hs

end BMSZ.MarkedCount
