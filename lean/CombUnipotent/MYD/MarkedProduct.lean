import CombUnipotent.MYD.MarkedCountFull
import CombUnipotent.Orbit.SignatureSum

/-! # Product formula for marked diagrams across all real forms

Every positive unrestricted multiplicity m gives 4m choices, including
the two end splits. A constrained multiplicity must be even and has only
one marking. The product counts the entire diagram set of Proposition 4.11.
-/

namespace BMSZ.MarkedCount
open Analysis (Kind)
open DualPart Orbit Orbit.SYD
open Counting (root Form Branch)

variable {γ : RootType} {dp xs : DualPart} {s : Kind} {z : Signs}

/-- At the entry with index i the row has length i+1. -/
def constrained (γ : RootType) (i : ℕ) : Bool :=
  decide ((i + 1) % 2 = if γ = .C ∨ γ = .M then 1 else 0)

theorem constrained_succ (γ : RootType) (i : ℕ) :
    constrained γ (i + 1) = constrained γ.dualDescent i := by
  cases γ <;> simp [constrained, RootType.dualDescent] <;> omega

/-- Factor at one length, including the empty group of rows. -/
def rowFactor (fixed : Bool) (x y : ℕ) :=
  if x < y then 0
  else if fixed then (if (x - y) % 2 = 0 then 1 else 0)
  else if x - y = 0 then 1 else 4 * (x - y)

theorem length_rowPairs (γ : RootType) (x y : ℕ) :
    (rowPairs γ x y).length = rowFactor (constrained γ 0) x y := by
  by_cases h : y ≤ x
  · cases γ <;> simp [rowPairs, rowFactor, constrained, h, Nat.not_lt.mpr h, length_freePairs]
    all_goals split <;> rfl
  · simp [rowPairs, rowFactor, h, Nat.lt_of_not_le h]

/-- Closed product over all row lengths with no signature restriction. -/
def allCount (γ : RootType) (xs : DualPart) : ℕ :=
  ∏ i ∈ Finset.range xs.length,
    rowFactor (constrained γ i) (xs.getD i 0) (xs.getD (i + 1) 0)

theorem allCount_cons (γ : RootType) (x : ℕ) (xs : DualPart) :
    allCount γ (x :: xs) = rowFactor (constrained γ 0) x (first xs) *
      allCount γ.dualDescent xs := by
  rw [allCount, List.length_cons, Finset.prod_range_succ', mul_comm]
  simp only [constrained_succ, List.getD_cons_succ]
  rfl

theorem length_diagrams (γ : RootType) (xs : DualPart) :
    (diagrams γ xs).length = allCount γ xs := by
  induction xs generalizing γ with
  | nil => simp [diagrams, allCount]
  | cons x xs ih =>
    rw [diagrams, List.length_flatMap, allCount_cons]
    simp only [List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_rowPairs, ih]

theorem diagrams_bijOn (dp : DualPart) (γ : RootType) :
    Set.BijOn (fun E ↦ ACResult.realize [(1, E)])
      (↑(diagrams γ (bvCols dp γ)).toFinset : Set ILS) (DiagramSet dp γ) := by
  have he (E : ILS) : E ∈ (diagrams γ (bvCols dp γ)).toFinset ↔ IsDiagram dp γ E :=
    List.mem_toFinset.trans mem_bv
  refine ⟨fun E hE ↦ ⟨E, (he E).mp hE, rfl⟩, ?_, ?_⟩
  · intro E hE F hF h
    exact ACResult.singleton_eq (((he E).mp hE).width.trans ((he F).mp hF).width.symm) h
  · rintro _ ⟨E, hE, rfl⟩
    exact ⟨E, (he E).mpr hE, rfl⟩

theorem diagramSet_finite (dp : DualPart) (γ : RootType) : (DiagramSet dp γ).Finite :=
  (diagrams_bijOn dp γ).finite_iff_finite.mp (Finset.finite_toSet _)

theorem card_diagramSet (dp : DualPart) (γ : RootType) :
    Nat.card (DiagramSet dp γ) = allCount γ (bvCols dp γ) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (diagrams_bijOn dp γ).bijective)]
  change Nat.card ↥(diagrams γ (bvCols dp γ)).toFinset = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup
    (nodup_diagrams _ _), length_diagrams]

/-- All ordinary ordered real forms at total dimension N. For the symplectic
and metaplectic groups retain only a balanced pair. -/
def forms (γ : RootType) (N : ℕ) : Finset Signs :=
  (signatures (ordinary γ) N).filter fun z ↦ oddFree (ordinary γ) = true ∨ z.1 = z.2

theorem mem_forms {N : ℕ} :
    z ∈ forms γ N ↔ z.1 + z.2 = N ∧ RowOK (ordinary γ) z := by
  cases γ <;> simp [forms, ordinary, RowOK, oddFree, quaternionic]

theorem mem_forms_iff (hr : quaternionic s = false) :
    z ∈ forms (root s) (orbitDim dp (root s)) ↔ Form dp s z := by
  rw [mem_forms, Construction.root_ordinary hr]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.dimension, h.allowed⟩⟩

/-- Sum over all signatures by partitioning the reference enumeration. -/
theorem sum_forColumns (γ : RootType) (xs : DualPart) :
    ∑ z ∈ forms γ xs.sum, forColumns γ xs z = allCount γ xs := by
  let f (E : ILS) := sig E.unmark
  have hm : Set.MapsTo f (↑(diagrams γ xs).toFinset : Set ILS) ↑(forms γ xs.sum) := by
    intro E he
    obtain ⟨hv, hc⟩ := mem_diagrams.mp (List.mem_toFinset.mp he)
    exact mem_forms.mpr ⟨(sig_total _).trans (congrArg List.sum hc), (unmark_typed hv).signature⟩
  rw [← length_diagrams, ← List.toFinset_card_of_nodup (nodup_diagrams γ xs),
    Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro z _
  rw [forColumns_eq_length, ← List.toFinset_card_of_nodup (nodup_fixed γ xs z)]
  congr 1
  ext E
  simp [fixed, f]

theorem sum_diagramFibre (dp : DualPart) (γ : RootType) :
    (∑ z ∈ forms γ (bvCols dp γ).sum, Nat.card (DiagramFibre dp γ z)) =
      Nat.card (DiagramSet dp γ) := by
  simp_rw [← count_spec, count, card_diagramSet, sum_forColumns]

theorem sum_fullCount (dp : DualPart) (γ : RootType) :
    ∑ z ∈ forms γ (bvFull dp γ).sum, fullCount dp γ z = allCount γ (bvFull dp γ) :=
  sum_forColumns _ _

theorem quasi_construction_total (h : OrbitInput dp (root s)) (hr : quaternionic s = false)
    (hq : Quasi dp (root s)) :
    (∑ z ∈ forms (root s) (orbitDim dp (root s)), Construction.count dp s z) =
      allCount (root s) (bvCols dp (root s)) := by
  rw [← sum_forColumns, (bvCols_spec h).dimension]
  apply Finset.sum_congr rfl
  intro z _
  rw [Construction.count_good h, forColumns_spec, fibre_bv, Construction.card_diagramFibre h hr hq]

theorem quasi_counting_total (h : OrbitInput dp (root s)) (hr : quaternionic s = false)
    (hq : Quasi dp (root s)) (i : Branch) :
    Construction.twists dp s *
      (∑ z ∈ forms (root s) (orbitDim dp (root s)), Counting.count dp s z i) =
      allCount (root s) (bvCols dp (root s)) := by
  rw [Finset.mul_sum, ← quasi_construction_total h hr hq]
  apply Finset.sum_congr rfl
  intro z _
  rw [Counting.count_eq h.dualOrbit, Counting.good_only h, Construction.count_good h]

end BMSZ.MarkedCount
