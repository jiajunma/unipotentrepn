import CombUnipotent.Construction.Quasi
import CombUnipotent.Construction.Count

/-! # Counting the marked diagrams in Construction, Proposition 4.11

The two terminal labels in type B belong to the input list. The determinant
acts separately. The cardinality statements hold at every ordered pair, while
the checked count accepts precisely the signatures of real forms.
-/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {xs : DualPart} {γ : RootType}

/-- A good-parity input passes the orbit test of the mixed-parity algorithm. -/
theorem OrbitInput.dualOrbit (h : OrbitInput xs γ) : DualOrbit xs γ := by
  refine ⟨h.sorted, h.positive, ?_, ?_⟩
  · rw [uniform_sum_mod h.row_mod]
    cases γ <;> simp [oddRows]
    · exact h.length_C rfl
    · exact h.length_D rfl
  · intro k hk
    have hn : k ∉ xs := by
      intro hm
      have := h.row_mod k hm
      have := badParity_add γ
      omega
    rw [List.count_eq_zero.mpr hn]

/-- Multiplicity of one ordered signature in the actual list of extended paintings. -/
def extendedMultiplicity (xs : DualPart) (γ : RootType) (z : Signs) : ℕ :=
  (extended xs γ).countP fun t ↦ t.1.signature == z

theorem extendedMultiplicity_eq (h : GoodParity xs γ) (z : Signs) :
    extendedMultiplicity xs γ z = countGood xs γ z := by
  rw [countGood, SignatureCounts.coeff, (family_perm_extended h).count_eq, List.count_eq_countP,
    List.countP_map]
  rfl

private theorem finite_marked_rows (n k : ℕ) :
    {E : ILS | E.length = n ∧ rows E.unmark ≤ k}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : ILS)).subset
    exact fun _ h ↦ List.length_eq_zero_iff.mp h.1
  | succ n ih =>
    have hi := Set.finite_Icc (-(k : ℤ)) k
    refine (((hi.prod hi).prod ih).image fun t ↦ t.1 :: t.2).subset ?_
    rintro (_ | ⟨⟨p, q⟩, E⟩) ⟨hl, hr⟩
    · simp at hl
    · refine ⟨((p, q), E), ?_, rfl⟩
      simp only [unmark_cons, absPair, rows] at hr
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, Nat.succ.inj hl, by omega⟩

/-- The fixed BV width and the first column bound all marked entries, even
when the partition is not quasi-distinguished. -/
theorem diagramFibre_finite (xs : DualPart) (γ : RootType) (z : Signs) :
    (DiagramFibre xs γ z).Finite := by
  have hf := finite_marked_rows (bvCols xs γ).length (first (bvCols xs γ))
  refine (hf.image fun E ↦ ACResult.realize [(1, E)]).subset ?_
  rintro _ ⟨E, he, _, rfl⟩
  have hc : first (cols E.unmark) = first (bvCols xs γ) := he.shape 0
  rw [first_cols] at hc
  exact ⟨E, ⟨he.width, hc.le⟩, rfl⟩

/-- The terminal labels of B have the same target fibre. -/
theorem diagramFibre_of_ordinary {δ : RootType} (he : ordinary γ = ordinary δ)
    (xs : DualPart) (z : Signs) : DiagramFibre xs γ z = DiagramFibre xs δ z := by
  ext L
  constructor
  · rintro ⟨E, hE, hs, hl⟩
    exact ⟨E, hE.of_ordinary he, hs, hl⟩
  · rintro ⟨E, hE, hs, hl⟩
    exact ⟨E, hE.of_ordinary he.symm, hs, hl⟩

/-- No choice of a determinant bit remains in dimension zero. -/
theorem diagramFibre_nil_D (z : Signs) :
    DiagramFibre [] .D z = if z = (0, 0) then {ACResult.realize [(1, [])]} else ∅ := by
  have hd : IsDiagram [] .D [] :=
    ⟨by intro i hi; simp at hi, fun _ ↦ rfl, rfl⟩
  have hm : ACResult.realize [(1, [])] ∈ DiagramFibre [] .D (0, 0) := ⟨[], hd, rfl, rfl⟩
  ext L
  constructor
  · rintro ⟨E, hE, hs, rfl⟩
    have he : E = [] := List.length_eq_zero_iff.mp hE.width
    subst E
    have hz := fibre_unique (show ACResult.realize [(1, [])] ∈ DiagramFibre [] .D z from
      ⟨[], hd, hs, rfl⟩) hm
    rw [ite_eq_left hz]
    exact Set.mem_singleton _
  · split
    · rintro rfl
      subst z
      exact hm
    · simp

theorem card_diagramFibre_nil_D (z : Signs) :
    Nat.card (DiagramFibre [] .D z) = if z = (0, 0) then 1 else 0 := by
  rw [Nat.card_coe_set_eq, diagramFibre_nil_D]
  split <;> simp

end DualPart

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs}

/-- The equivalence sends the labels to the actual determinant-translated cycle. -/
noncomputable def diagramEquiv (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) (z : Signs) : Labels xs s z ≃ DiagramFibre xs (root s) z :=
  let hb := quasi_labels h hr hq z
  (Equiv.ofInjective _ hb.1).trans (Equiv.subtypeEquivRight (Set.ext_iff.mp hb.2))

/-- The signature check is necessary independently of quasi-distinction. -/
theorem diagramFibre_form (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hn : (DiagramFibre xs (root s) z).Nonempty) : Form xs s z := by
  obtain ⟨_, E, he, hs, _⟩ := hn
  have hz : SYD.sig E.unmark = z := by
    rw [SYD.unmark_sig] at hs
    simpa [SYD.intPair, Prod.ext_iff] using hs
  have hb := bvCols_spec h
  rw [← hz]
  refine ⟨(SYD.sig_total _).trans ((he.shape.size hb.sorted).trans hb.dimension), ?_⟩
  have ht := (SYD.unmark_typed he.valid).signature
  rwa [root_ordinary hr] at ht

/-- Proposition 4.11 at the prescribed signature, including the primitive selections. -/
theorem card_diagramFibre (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) (z : Signs) :
    Nat.card (DiagramFibre xs (root s) z) = twists xs s * goodCount xs s z :=
  (Nat.card_congr (diagramEquiv h hr hq z).symm).trans (card_labels h z)

/-- Both B lists are counted at the same signature before the determinant twist. -/
theorem card_diagramFibre_B (h : OrbitInput xs .Bplus) (hq : Quasi xs .Bplus) (z : Signs) :
    Nat.card (DiagramFibre xs .Bplus z) =
      2 * (extendedMultiplicity xs .Bplus z + extendedMultiplicity xs .Bminus z) := by
  have hm : GoodParity xs .Bminus := h.parity
  rw [extendedMultiplicity_eq h.parity, extendedMultiplicity_eq hm, countGood_B h.parity]
  exact card_diagramFibre (s := .B) h rfl hq z

/-- In C and M the multiplicity is unchanged. Only nonempty D has an extra bit. -/
theorem card_diagramFibre_other (h : OrbitInput xs (root s)) (hs : s = .C ∨ s = .M ∨ s = .D)
    (hq : Quasi xs (root s)) (z : Signs) :
    Nat.card (DiagramFibre xs (root s) z) =
      (if s = .D ∧ xs ≠ [] then 2 else 1) * extendedMultiplicity xs (root s) z := by
  have hr : quaternionic s = false := by rcases hs with rfl | rfl | rfl <;> rfl
  rw [card_diagramFibre h hr hq, extendedMultiplicity_eq h.parity, countGood_eq h.parity]
  rcases hs with rfl | rfl | rfl <;>
    simp [twists, goodCount, decorations, specialCount, quaternionic]

/-- The executable full-group count on a pure good-parity input. -/
theorem count_good (h : OrbitInput xs (root s)) (z : Signs) :
    count xs s z = twists xs s * goodCount xs s z := by
  have hg : good xs s = xs :=
    List.filter_eq_self.mpr fun k hk ↦ beq_iff_eq.mpr (h.row_mod k hk)
  rw [count, hg, Counting.count_eq h.dualOrbit, good_only h]

/-- On good parity the two checked programs differ by the determinant factor
alone. Both reject the same invalid pairs. -/
theorem count?_good (h : OrbitInput xs (root s)) (z : Signs) (i : Branch) :
    (Counting.count? xs s z i).map (twists xs s * ·) = count? xs s z := by
  rw [count?, Counting.count?, count_good h, Counting.count_eq h.dualOrbit, good_only h]
  split <;> rfl

/-- The checked program counts marked diagrams without enumerating the paintings. -/
theorem count?_diagramFibre (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) (hz : Form xs s z) :
    count? xs s z = some (Nat.card (DiagramFibre xs (root s) z)) := by
  rw [count?, ite_eq_left ⟨h.dualOrbit, hz⟩, count_good h, card_diagramFibre h hr hq]

theorem count?_diagramFibre_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) {n : ℕ} :
    count? xs s z = some n ↔ Form xs s z ∧ Nat.card (DiagramFibre xs (root s) z) = n := by
  constructor
  · intro he
    obtain ⟨_, hz, _⟩ := count?_spec.mp he
    exact ⟨hz, Option.some.inj ((count?_diagramFibre h hr hq hz).symm.trans he)⟩
  · rintro ⟨hz, rfl⟩
    exact count?_diagramFibre h hr hq hz

/-- A form specified by either B label gives the same full-group count. -/
theorem count?_ordinary_diagramFibre {γ : RootType} (h : OrbitInput xs γ) (hq : Quasi xs γ)
    (hz : Form xs (ordinary γ) z) :
    count? xs (ordinary γ) z = some (Nat.card (DiagramFibre xs γ z)) := by
  have hr : quaternionic (ordinary γ) = false := by cases γ <;> rfl
  have he := (root_ordinary hr).symm
  rw [diagramFibre_of_ordinary he]
  exact count?_diagramFibre (h.of_ordinary he) hr (hq.of_ordinary he) hz

/-- A returned zero certifies emptiness, distinct from rejection of an invalid pair. -/
theorem count?_zero_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) :
    count? xs s z = some 0 ↔ Form xs s z ∧ DiagramFibre xs (root s) z = ∅ := by
  rw [count?_diagramFibre_iff h hr hq, Nat.card_coe_set_eq,
    Set.ncard_eq_zero (diagramFibre_finite _ _ _)]

/-- Nonemptiness is detected without a separate validation assumption. -/
theorem count?_positive_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) :
    (∃ n, count? xs s z = some n ∧ 0 < n) ↔ (DiagramFibre xs (root s) z).Nonempty := by
  have hp : 0 < Nat.card (DiagramFibre xs (root s) z) ↔
      (DiagramFibre xs (root s) z).Nonempty := by
    rw [Nat.card_coe_set_eq, Set.ncard_pos (diagramFibre_finite _ _ _)]
  constructor
  · rintro ⟨n, he, hn⟩
    obtain ⟨_, rfl⟩ := (count?_diagramFibre_iff h hr hq).mp he
    exact hp.mp hn
  · intro hn
    exact ⟨_, count?_diagramFibre h hr hq (diagramFibre_form h hr hn), hp.mpr hn⟩

end BMSZ.Construction
