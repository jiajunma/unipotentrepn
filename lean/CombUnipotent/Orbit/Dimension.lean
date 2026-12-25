import CombUnipotent.Orbit.Descent
import CombUnipotent.MYD.Algorithm
import CombUnipotent.Classical.Signature

/-!
# Dimensions of the forms, paintings and nilpotent orbit

We count boxes in the actual selected pair of diagrams (8.9), for *every*
primitive selection. The last odd row is unpaired and cannot be selected.
-/

namespace DualPart

variable {xs : DualPart} {x y : ℕ} {γ : RootType} {wp : PPSet}

theorem sum_regular (xs : DualPart) : (regular xs).sum = xs.sum := by
  unfold regular
  rw [(List.mergeSort_perm _ _).sum_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [ih]

private theorem pair_area (p swap : Bool) (x y : ℕ)
    (hx : x % 2 = p.toNat) (hy : y % 2 = p.toNat) :
    2 * ((pairHeights p swap x y).1 + (pairHeights p swap x y).2) = x + y := by
  cases p <;> cases swap <;> simp [pairHeights] at * <;> omega

theorem paired_area (p : Bool) (xs : DualPart) (wp : PPSet)
    (hm : ∀ z ∈ xs, z % 2 = p.toNat)
    (hl : p = true → xs.length % 2 = 1 → xs.length / 2 ∉ wp) :
    2 * (((paired p xs wp).map Prod.fst).sum + ((paired p xs wp).map Prod.snd).sum) +
      xs.length % 2 * p.toNat = xs.sum := by
  match xs with
  | [] => simp [paired]
  | [x] =>
    have hx := hm x (by simp)
    cases p with
    | false =>
      by_cases h : 0 ∈ wp <;> simp [paired, pairHeights, h] at hx ⊢ <;> omega
    | true =>
      have hn : 0 ∉ wp := by simpa using hl rfl rfl
      simp [paired, pairHeights, hn] at hx ⊢
      omega
  | x :: y :: xs =>
    simp only [List.forall_mem_cons] at hm
    have ih := paired_area p xs wp.descendCM hm.2.2 (by
      intro hp hlen
      rw [PPSet.mem_descendCM]
      have h := hl hp (by simp; omega)
      simp only [List.length_cons] at h
      rwa [show xs.length / 2 + 1 = (xs.length + 1 + 1) / 2 by omega])
    have ha := pair_area p (decide (0 ∈ wp)) x y hm.1 hm.2.1
    simp only [paired, List.map_cons, List.sum_cons, List.length_cons,
      show (xs.length + 1 + 1) % 2 = xs.length % 2 by omega]
    omega

private theorem selected_last (h : OrbitInput xs γ) (hw : wp ∈ selections xs γ) :
    let d := γ.pairStart 0 - 1
    oddRows γ = true → (xs.drop d).length % 2 = 1 →
      (xs.drop d).length / 2 ∉ wp := by
  intro d ho hl hs
  have hp := ((mem_primitivePairs_of_goodParity h.parity _).mp
    (Finset.mem_powerset.mp hw hs)).2
  rw [ho] at hp
  have hh : xs.length ≤ γ.pairStart ((xs.drop d).length / 2) := by
    unfold d at *
    cases γ <;> simp [RootType.pairStart] at hl ⊢ <;> omega
  simp only [List.length_drop] at hh
  simp [row, h.regular, List.getD, List.getElem?_eq_none hh] at hp

def oddDimension (γ : RootType) : ℕ :=
  if γ = .Bplus ∨ γ = .Bminus then 1 else 0

theorem raw_area (h : OrbitInput xs γ) (hw : wp ∈ selections xs γ) :
    2 * ((rawColumns xs γ wp).1.sum + (rawColumns xs γ wp).2.sum) +
      oddDimension γ = orbitDim xs γ := by
  have ha := paired_area (oddRows γ) (xs.drop (γ.pairStart 0 - 1)) wp
    (fun z hz ↦ h.row_mod z (List.mem_of_mem_drop hz)) (selected_last h hw)
  cases γ with
  | C =>
    have hl := h.length_C rfl
    simp [rawColumns, RootType.pairStart, oddRows, oddDimension, orbitDim, hl] at ha ⊢
    omega
  | M => simpa [rawColumns, RootType.pairStart, oddRows, oddDimension, orbitDim] using ha
  | Bplus | Bminus | D =>
    cases xs with
    | nil => simp [rawColumns, oddDimension, RootType.pairStart, paired, orbitDim]
    | cons x xs =>
      have hm := h.head_mod
      have hl := h.length_D
      simp [rawColumns, oddDimension, RootType.pairStart, oddRows, orbitDim] at ha hm hl ⊢
      omega

/-- The common dimension of all selected shapes, including the extra B sign. -/
theorem shapes_dimension (h : OrbitInput xs γ) (hw : wp ∈ selections xs γ) :
    2 * ((shapes xs γ wp).1.card + (shapes xs γ wp).2.card) +
      oddDimension γ = orbitDim xs γ := by
  have hp : (shapes xs γ wp).1.colLens = (columnLists xs γ wp).1 :=
    congrArg Prod.fst (shapes_colLens xs γ wp)
  have hq : (shapes xs γ wp).2.colLens = (columnLists xs γ wp).2 :=
    congrArg Prod.snd (shapes_colLens xs γ wp)
  rw [← YoungDiagram.sum_colLens_eq_card, ← YoungDiagram.sum_colLens_eq_card, hp, hq]
  simp only [columnLists, h.regular, sum_regular]
  exact raw_area h hw

theorem selected_signature (h : OrbitInput xs γ) (hw : wp ∈ selections xs γ)
    {τ : PBP} (ht : τ ∈ atSelection xs γ wp) :
    τ.signature.1 + τ.signature.2 = orbitDim xs γ := by
  obtain ⟨rfl, hp, hq⟩ := (mem_atSelection _ _ _ _).mp ht
  rw [← shapes_dimension h hw, ← hp, ← hq, YoungDiagram.card, YoungDiagram.card,
    τ.P.card_eq_sum_countSym, τ.Q.card_eq_sum_countSym]
  cases he : τ.γ <;> simp [PBP.signature, oddDimension, he] <;> omega

theorem family_dimension (h : OrbitInput xs γ) {τ : PBP} (ht : (τ, wp) ∈ family xs γ) :
    τ.signature.1 + τ.signature.2 = orbitDim xs γ := by
  obtain ⟨hw, ht⟩ := (mem_family _ _ _ _).mp ht
  exact selected_signature h ((mem_selections _ _ _).mpr hw) ((mem_atSelection _ _ _ _).mpr ht)

theorem extended_dimension (h : OrbitInput xs γ) {τ : PBP} (ht : (τ, wp) ∈ extended xs γ) :
    τ.signature.1 + τ.signature.2 = orbitDim xs γ :=
  selected_signature h (wp := ∅) (Finset.mem_powerset.mpr (Finset.empty_subset _))
    ((mem_atSelection _ _ _ _).mpr ((mem_extended _ _ _ _).mp ht).2)

/-- The classical space realized by the algorithm and its dual orbit
have equal dimensions. -/
theorem form_dimension (h : OrbitInput xs γ) {τ : PBP} (ht : (τ, wp) ∈ extended xs γ) :
    τ.classicalSpace.gradingSignature.1 + τ.classicalSpace.gradingSignature.2 =
      (bvDiagram h).card := by
  rw [PBP.gradingSignature_eq, bvDiagram_card, extended_dimension h ht]

end DualPart
