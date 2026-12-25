import CombUnipotent.MYD.Compute
import CombUnipotent.MYD.Enumerate
import CombUnipotent.MYD.Primitive
import CombUnipotent.MYD.PairShift
import CombUnipotent.CountingProof.Section10
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From a dual partition to painted bipartitions and cycles

`family` labels paintings of the Weyl group shapes (8.9) by their own subset.
`extended` pairs each painting of the special shapes with every subset.
The latter pairs are the inputs to (11.2). `computeAll` retains the input and
the full result of each computation, including a possible failed descent check.
-/

namespace DualPart

/-- Enumerate the powerset using the order of the primitive indices. -/
def selectionList (dp : DualPart) (γ : RootType) : List PPSet :=
  (primitivePairs dp γ).sort.sublists.map List.toFinset

theorem mem_selectionList (dp : DualPart) (γ : RootType) (wp : PPSet) :
    wp ∈ selectionList dp γ ↔ wp ∈ selections dp γ := by
  rw [selectionList, List.mem_map, selections, Finset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩ k hk
    exact (Finset.mem_sort _).mp ((List.mem_sublists.mp hs).subset (List.mem_toFinset.mp hk))
  · intro h
    refine ⟨(primitivePairs dp γ).sort.filter (fun k ↦ k ∈ wp),
      List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext k
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun hk ↦ h hk)

theorem toFinset_selectionList (dp : DualPart) (γ : RootType) :
    (selectionList dp γ).toFinset = selections dp γ := by
  ext wp
  rw [List.mem_toFinset, mem_selectionList]

theorem length_selectionList (dp : DualPart) (γ : RootType) :
    (selectionList dp γ).length = 2 ^ (primitivePairs dp γ).card := by
  rw [selectionList, List.length_map, List.length_sublists, Finset.length_sort]

theorem nodup_selectionList (dp : DualPart) (γ : RootType) : (selectionList dp γ).Nodup := by
  change Multiset.Nodup (selectionList dp γ : Multiset PPSet)
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (selectionList dp γ).toFinset.card = (selectionList dp γ).length
  rw [toFinset_selectionList, card_selections, length_selectionList]

/-- The paintings attached to a single choice of Weyl group shapes. -/
def atSelection (dp : DualPart) (γ : RootType) (wp : PPSet) : List PBP :=
  let μ := shapes dp γ wp
  PBP.enumerate γ μ.1 μ.2

theorem mem_atSelection (dp : DualPart) (γ : RootType) (wp : PPSet) (τ : PBP) :
    τ ∈ atSelection dp γ wp ↔ τ.γ = γ ∧ τ.P.shape = (shapes dp γ wp).1 ∧
      τ.Q.shape = (shapes dp γ wp).2 :=
  PBP.mem_enumerate _ _ _ _

theorem nodup_atSelection (dp : DualPart) (γ : RootType) (wp : PPSet) :
    (atSelection dp γ wp).Nodup :=
  PBP.nodup_enumerate _ _ _

theorem length_atSelection (dp : DualPart) (γ : RootType) (wp : PPSet) :
    (atSelection dp γ wp).length =
      Fintype.card (PBPSet γ (shapes dp γ wp).1 (shapes dp γ wp).2) :=
  PBP.length_enumerate _ _ _

/-- Disjoint union of the paintings on their own shapes, as in fill_drc. -/
def family (dp : DualPart) (γ : RootType) : List (PBP × PPSet) :=
  (selectionList dp γ).flatMap fun wp ↦ (atSelection dp γ wp).map (·, wp)

theorem mem_family (dp : DualPart) (γ : RootType) (τ : PBP) (wp : PPSet) :
    (τ, wp) ∈ family dp γ ↔ wp.IsPrimitiveFor γ (row dp) ∧ τ.γ = γ ∧
      τ.P.shape = (shapes dp γ wp).1 ∧ τ.Q.shape = (shapes dp γ wp).2 := by
  simp [family, mem_selectionList, mem_selections, mem_atSelection]

theorem nodup_family (dp : DualPart) (γ : RootType) : (family dp γ).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun wp _ ↦ (nodup_atSelection dp γ wp).map (by simp [Function.Injective]), ?_⟩
  apply (List.nodup_iff_pairwise_ne.mp (nodup_selectionList dp γ)).imp
  intro u v huv
  apply List.disjoint_left.mpr
  rintro _ hx hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, h⟩ := List.mem_map.mp hy
  exact huv (congrArg Prod.snd h.symm)

theorem length_family (dp : DualPart) (γ : RootType) :
    (family dp γ).length =
      ∑ wp ∈ selections dp γ, Fintype.card (PBPSet γ (shapes dp γ wp).1 (shapes dp γ wp).2) := by
  rw [← toFinset_selectionList, List.sum_toFinset _ (nodup_selectionList dp γ)]
  simp only [family, List.length_flatMap, List.length_map, length_atSelection]

/-- Extended PBPs. Both shapes come from the empty selection for every wp. -/
def extended (dp : DualPart) (γ : RootType) : List (PBP × PPSet) :=
  atSelection dp γ ∅ ×ˢ selectionList dp γ

theorem mem_extended (dp : DualPart) (γ : RootType) (τ : PBP) (wp : PPSet) :
    (τ, wp) ∈ extended dp γ ↔ wp.IsPrimitiveFor γ (row dp) ∧ τ.γ = γ ∧
      τ.P.shape = (shapes dp γ ∅).1 ∧ τ.Q.shape = (shapes dp γ ∅).2 := by
  rw [extended, List.mem_product, mem_selectionList, mem_selections, mem_atSelection, and_comm]

theorem nodup_extended (dp : DualPart) (γ : RootType) : (extended dp γ).Nodup :=
  (nodup_atSelection dp γ ∅).product (nodup_selectionList dp γ)

theorem length_extended (dp : DualPart) (γ : RootType) :
    (extended dp γ).length =
      Fintype.card (PBPSet γ (shapes dp γ ∅).1 (shapes dp γ ∅).2) *
        2 ^ (primitivePairs dp γ).card := by
  rw [extended, List.length_product, length_atSelection, length_selectionList]

/-- For type M, the individual shape changes give equality of the two list lengths. -/
theorem length_family_M (dp : DualPart) : (family dp .M).length = (extended dp .M).length := by
  rw [length_family, length_extended]
  change (∑ wp ∈ selections dp .M, Fintype.card (Paintings dp .M wp)) =
    Fintype.card (Paintings dp .M ∅) * _
  rw [Finset.sum_congr rfl (fun wp _ ↦ card_paintings_M dp wp), Finset.sum_const,
    smul_eq_mul, card_selections, Nat.mul_comm]

/-- A checked descent stays in the extended input list for the remaining rows.
The special shapes descend with the empty subset, even when the label selects (1,2). -/
theorem descend_mem_extended {dp : DualPart} {γ : RootType} {τ υ : PBP} {wp : PPSet}
    (h : (τ, wp) ∈ extended dp γ) (hd : τ.IsDescent υ) :
    (υ, wp.descend γ) ∈ extended (regular dp).tail υ.γ := by
  obtain ⟨hm, rfl, hP, hQ⟩ := (mem_extended _ _ _ _).mp h
  have hl : τ.γ.IsLiftFrom υ.γ := hd.label.symm ▸ τ.isLiftFrom_nextType
  have empty (δ : RootType) : PPSet.descend ∅ δ = ∅ := by
    cases δ <;> simp [PPSet.descend, PPSet.descendBD, PPSet.descendCM]
  have he := shapes_descend dp hl (wp := ∅) (by simp [PPSet.hasPair_one])
  rw [empty] at he
  refine (mem_extended _ _ _ _).mpr ⟨?_, rfl, ?_, ?_⟩
  · exact (mem_selections _ _ _).mp (descend_mem_selections ((mem_selections _ _ _).mpr hm) hl)
  · rw [hd.shapeP, PBP.nextShapeP, hP, he]
  · rw [hd.shapeQ, PBP.nextShapeQ, hQ, he]

/-- Compute (11.2) for each extended PBP. A zero cycle gives some [], and a
failed intermediate check gives none. Both outputs retain the input label. -/
def computeAll (dp : DualPart) (γ : RootType) : List (PBP × PPSet × Option ACResult) :=
  (extended dp γ).map fun (τ, wp) ↦ (τ, wp, τ.computeAC wp)

theorem mem_computeAll (dp : DualPart) (γ : RootType) (τ : PBP) (wp : PPSet)
    (out : Option ACResult) :
    (τ, wp, out) ∈ computeAll dp γ ↔ (τ, wp) ∈ extended dp γ ∧ τ.computeAC wp = out := by
  simp [computeAll, List.mem_map]

theorem mem_computeAll_some (dp : DualPart) (γ : RootType) (τ : PBP) (wp : PPSet)
    (ac : ACResult) :
    (τ, wp, some ac) ∈ computeAll dp γ ↔ (τ, wp) ∈ extended dp γ ∧
      ∃ base ts, ts.length = τ.depth ∧ ts.headD base = τ ∧
        PBP.IsDescentChain base ts ∧ PBP.paintedAC base.γ ts wp = ac := by
  rw [mem_computeAll, PBP.computeAC_spec]

theorem mem_computeAll_none (dp : DualPart) (γ : RootType) (τ : PBP) (wp : PPSet) :
    (τ, wp, none) ∈ computeAll dp γ ↔ (τ, wp) ∈ extended dp γ ∧ τ.descentChain? = none := by
  simp [mem_computeAll, PBP.computeAC]

theorem inputs_computeAll (dp : DualPart) (γ : RootType) :
    (computeAll dp γ).map (fun t ↦ (t.1, t.2.1)) = extended dp γ := by
  simp [computeAll, Function.comp_def]

theorem nodup_computeAll (dp : DualPart) (γ : RootType) : (computeAll dp γ).Nodup := by
  apply (nodup_extended dp γ).map
  rintro ⟨τ, w⟩ ⟨ρ, v⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

theorem length_computeAll (dp : DualPart) (γ : RootType) :
    (computeAll dp γ).length =
      Fintype.card (PBPSet γ (shapes dp γ ∅).1 (shapes dp γ ∅).2) *
        2 ^ (primitivePairs dp γ).card := by
  rw [computeAll, List.length_map, length_extended]

theorem computeAll_valid_sign {dp : DualPart} {γ : RootType} {τ : PBP} {wp : PPSet}
    {ac : ACResult} (h : (τ, wp, some ac) ∈ computeAll dp γ) :
    ∀ r ∈ ac, ILS.ValidFor r.2 γ ∧ ILS.sign r.2 = (↑τ.signature.1, ↑τ.signature.2) := by
  obtain ⟨he, hc⟩ := (mem_computeAll _ _ _ _ _).mp h
  rw [← ((mem_extended _ _ _ _).mp he).2.1]
  exact PBP.computeAC_valid_sign hc

/-- On successful nonempty descent, the recursive input occurs in the list for
the smaller partition. Its entry determines the value at the original input. -/
theorem computeAll_step {dp : DualPart} {γ : RootType} {τ υ : PBP} {wp : PPSet}
    {out : Option ACResult} (h : (τ, wp, out) ∈ computeAll dp γ) (hd : τ.IsDescent υ)
    (hn : τ.depth ≠ 0) :
    ∃ prev, (υ, wp.descend γ, prev) ∈ computeAll (regular dp).tail υ.γ ∧
      out = prev.map fun ac ↦ AC.step ac γ τ.signature.1 τ.signature.2 τ.epsilon
        (if γ = .C ∨ γ = .M then wp.epsilon else 0) := by
  obtain ⟨he, rfl⟩ := (mem_computeAll _ _ _ _ _).mp h
  obtain rfl := ((mem_extended _ _ _ _).mp he).2.1
  exact ⟨_, (mem_computeAll _ _ _ _ _).mpr ⟨descend_mem_extended he hd, rfl⟩,
    PBP.computeAC_step hd hn wp⟩

/-- A successful computation of depth at least two supplies the two checked
descents needed for the double-descent signature formulas. -/
theorem computeAll_two_descents {dp : DualPart} {γ : RootType} {τ : PBP} {wp : PPSet}
    {ac : ACResult} (h : (τ, wp, some ac) ∈ computeAll dp γ) (hd : 2 ≤ τ.depth) :
    ∃ υ ρ, τ.IsDescent υ ∧ υ.IsDescent ρ := by
  obtain ⟨_, base, ts, hl, he, hc, _⟩ := (mem_computeAll_some _ _ _ _ _).mp h
  match ts with
  | [] | [_] => simp at hl; omega
  | t :: u :: ts =>
    change t = τ at he
    subst t
    exact ⟨u, ts.headD base, hc.1, hc.2.1⟩

/-! ## Counts of the extended inputs, via [BMSZb, Propositions 10.11 and 10.12] -/

private theorem special_even (dp : DualPart) (γ : RootType) (hγ : oddRows γ = false)
    (hs : dp.SortedGE) (he : ∀ r ∈ dp, Even r) (hp : ∀ r ∈ dp, 0 < r) :
    ((shapes dp γ ∅).1.colLens, (shapes dp γ ∅).2.colLens) = specialColumns dp γ := by
  rw [shapes_colLens, columnLists_empty dp γ hs hp]
  intro r hr _
  rw [hγ]
  exact Nat.even_iff.mp (he r hr)

private theorem special_odd (dp : DualPart) (γ : RootType) (hγ : oddRows γ = true)
    (hs : dp.SortedGE) (ho : ∀ r ∈ dp, Odd r) :
    ((shapes dp γ ∅).1.colLens, (shapes dp γ ∅).2.colLens) = specialColumns dp γ := by
  have h (r : ℕ) (hr : r ∈ dp) : r % 2 = 1 := Nat.odd_iff.mp (ho r hr)
  rw [shapes_colLens, columnLists_empty dp γ hs]
  · intro r hr
    have := h r hr
    omega
  · intro r hr _
    rw [hγ]
    exact h r hr

theorem length_computeAll_B (dp : DualPart) (hs : dp.SortedGE)
    (he : ∀ r ∈ dp, Even r) (hp : ∀ r ∈ dp, 0 < r) :
    (computeAll dp .Bplus).length + (computeAll dp .Bminus).length =
      tripleSum (countPBP_B dp) * 2 ^ (primitivePairs dp .Bplus).card := by
  have h := special_even dp .Bplus rfl hs he hp
  simp only [specialColumns, Prod.mk.injEq] at h
  have hb := prop_10_11_B dp (shapes dp .Bplus ∅).1 (shapes dp .Bplus ∅).2
    h.1 h.2 hs he hp
  rw [length_computeAll, length_computeAll, ← hb, add_mul]
  rfl

theorem length_computeAll_D (dp : DualPart) (hs : dp.SortedGE) (ho : ∀ r ∈ dp, Odd r) :
    (computeAll dp .D).length = tripleSum (countPBP_D dp) * 2 ^ (primitivePairs dp .D).card := by
  have h := special_odd dp .D rfl hs ho
  simp only [specialColumns, Prod.mk.injEq] at h
  rw [length_computeAll, prop_10_11_D dp _ _ h.1 h.2 hs ho]

theorem length_computeAll_C (dp : DualPart) (hs : dp.SortedGE) (ho : ∀ r ∈ dp, Odd r)
    (hne : dp ≠ []) :
    (computeAll dp .C).length = countPBP_C dp * 2 ^ (primitivePairs dp .C).card := by
  have h := special_odd dp .C rfl hs ho
  simp only [specialColumns, Prod.mk.injEq] at h
  rw [length_computeAll, prop_10_12_C dp _ _ h.1 h.2 hs ho hne]

theorem length_computeAll_M (dp : DualPart) (hs : dp.SortedGE)
    (he : ∀ r ∈ dp, Even r) (hp : ∀ r ∈ dp, 0 < r) :
    (computeAll dp .M).length = countPBP_M dp * 2 ^ (primitivePairs dp .M).card := by
  have h := special_even dp .M rfl hs he hp
  simp only [specialColumns, Prod.mk.injEq] at h
  rw [length_computeAll, prop_10_12_M dp _ _ h.1 h.2 hs he hp]

/-! ## Rank one -/

private theorem selections_M_two : selectionList [2] .M = [∅, {0}] := by
  have h : primitivePairs [2] .M = {0} := by
    simp only [primitivePairs, row, regular, List.mergeSort_eq_insertionSort]
    decide +kernel
  rw [selectionList, h, Finset.sort_singleton]
  decide +kernel

/-- In the family, selecting the only pair moves the box to the right. -/
theorem family_M_two :
    (family [2] .M).map (fun t ↦ (t.1.P.shape.cells.card, t.1.Q.shape.cells.card, t.2)) =
      [(1, 0, ∅), (1, 0, ∅), (0, 1, {0}), (0, 1, {0})] := by
  simp only [family, selections_M_two, atSelection, shapes, regular,
    List.mergeSort_eq_insertionSort]
  decide +kernel

/-- The cycle calculation keeps the box on the left for either choice. -/
theorem computeAll_M_two :
    (computeAll [2] .M).map (fun t ↦ (t.1.P.paint 0 0, t.2.1, t.2.2)) =
      [(.s, ∅, some [(1, [(0, 0), (-1, 0)])]), (.s, {0}, some [(1, [(0, 0), (1, 0)])]),
       (.c, ∅, some [(1, [(0, 0), (0, -1)])]), (.c, {0}, some [(1, [(0, 0), (0, 1)])])] := by
  simp only [computeAll, extended, selections_M_two, atSelection, shapes, regular,
    List.mergeSort_eq_insertionSort]
  rfl

end DualPart
