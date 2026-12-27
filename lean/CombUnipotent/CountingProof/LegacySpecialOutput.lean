import CombUnipotent.CountingProof.LegacySpecial
import CombUnipotent.CountingProof.LegacyPacked
import CombUnipotent.CountingProof.Standalone

/-!
# Direct and dictionary enumeration of the special painting

The two paths enter the same strip generator with the same finite columns,
so these output lists agree in order. Comparing them with the abstract
enumerator only gives a permutation.
-/

noncomputable section
namespace BMSZ.Counting.LegacySpecial
open DualPart LegacyShapes LegacyFill
open LegacyTwist (Word packed packed_eq_iff_of_label)

variable {dp : DualPart} {γ : RootType} {w : PPSet}

def table (dp : DualPart) (γ : RootType) (w : PPSet) : Option Columns :=
  ((writes dp γ).find? (fun z ↦ decide (z.1 = w))).map Prod.snd

theorem table_eq (h : GoodParity dp γ) (hw : w ∈ selections dp γ) :
    table dp γ w = some (key dp γ w) := by
  have ha := (mem_writes h w (key dp γ w)).mpr ⟨hw,key_eq ..⟩
  unfold table
  cases he : (writes dp γ).find? (fun z ↦ decide (z.1 = w)) with
  | none =>
    exact absurd (decide_eq_true (show w = w from rfl))
      (List.find?_eq_none.mp he _ ha)
  | some z =>
    have hh := List.find?_some he
    have hz : z.1 = w := of_decide_eq_true hh
    have hm := ((mem_writes h z.1 z.2).mp (List.mem_of_find?_eq_some he)).2
    rw [hz] at hm
    rw [Option.map_some,hm,key_eq]

theorem table_empty (h : GoodParity dp γ) :
    table dp γ ∅ = some (key dp γ ∅) :=
  table_eq h (Finset.mem_powerset.mpr (Finset.empty_subset _))

def generate (γ : RootType) (cols : Columns) : Option (List PBP) := do
  let P ← YoungDiagram.ofColLens? cols.1
  let Q ← YoungDiagram.ofColLens? cols.2
  return fill γ P Q

theorem generate_key (dp : DualPart) (γ : RootType) (w : PPSet) :
    generate γ (key dp γ w) = some (fill γ (shapes dp γ w).1 (shapes dp γ w).2) := by
  rw [key_colLens]
  have he (P : YoungDiagram) : YoungDiagram.ofColLens? P.colLens = some P :=
    (YoungDiagram.ofColLens?_eq_some_iff _ _).mpr rfl
  simp [generate,he]

abbrev DRC := List Word × List Word

/-- The regularized column tuples returned by the direct helper. -/
def drcs (dp : DualPart) (γ : RootType) : Option (List DRC) :=
  ((direct dp γ).bind (generate γ)).map (List.map packed)

def selected (dp : DualPart) (γ : RootType) (w : PPSet) : List DRC :=
  (fill γ (shapes dp γ w).1 (shapes dp γ w).2).map packed

theorem from_table (h : GoodParity dp γ) (hw : w ∈ selections dp γ) :
    ((table dp γ w).bind (generate γ)).map (List.map packed) = some (selected dp γ w) := by
  rw [table_eq h hw,Option.bind_some,generate_key]
  rfl

theorem drcs_eq (dp : DualPart) (γ : RootType) :
    drcs dp γ = if γ = .D ∧ regular dp = [] then none else some (selected dp γ ∅) := by
  rw [drcs,direct_eq]
  split
  · rfl
  · rw [Option.bind_some,generate_key]
    rfl

theorem same_order (h : OrbitInput dp γ) (hs : γ ≠ .D ∨ dp ≠ []) :
    drcs dp γ = ((table dp γ ∅).bind (generate γ)).map (List.map packed) := by
  have he : ¬(γ = .D ∧ dp = []) := not_and_or.mpr hs
  rw [drcs,direct_eq,h.regular,ite_eq_right he,table_empty h.parity]

theorem selected_perm (dp : DualPart) (γ : RootType) (w : PPSet) :
    (selected dp γ w).Perm ((atSelection dp γ w).map packed) :=
  (enumeration _ _ _).map _

theorem selected_nodup (dp : DualPart) (γ : RootType) (w : PPSet) :
    (selected dp γ w).Nodup := by
  refine (selected_perm dp γ w).nodup_iff.mpr
    ((List.nodup_map_iff_inj_on (nodup_atSelection dp γ w)).mpr ?_)
  intro s hs t ht he
  have h₁ := ((mem_atSelection ..).mp hs).1
  have h₂ := ((mem_atSelection ..).mp ht).1
  exact (packed_eq_iff_of_label (h₁.trans h₂.symm)).mp he

theorem selected_length (h : OrbitInput dp γ) (hw : w ∈ selections dp γ) :
    (selected dp γ w).length = countPBP dp γ := by
  rw [(selected_perm dp γ w).length_eq,List.length_map]
  exact countPBP_exact h hw

theorem counted (h : OrbitInput dp γ) (hs : γ ≠ .D ∨ dp ≠ []) :
    ∃ L, drcs dp γ = some L ∧ L.Nodup ∧ L.length = countPBP dp γ ∧
      L.Perm ((atSelection dp γ ∅).map packed) := by
  have hw : ∅ ∈ selections dp γ := Finset.mem_powerset.mpr (Finset.empty_subset _)
  refine ⟨selected dp γ ∅,?_,selected_nodup ..,selected_length h hw,selected_perm ..⟩
  rw [same_order h hs,from_table h.parity hw]

end BMSZ.Counting.LegacySpecial
