import CombUnipotent.CountingProof.LegacyTailD
import CombUnipotent.CountingProof.BCells
import CombUnipotent.CountingProof.DCells
import CombUnipotent.CountingProof.BDInjective
import CombUnipotent.MYD.LegacyAC

/-!
# The B and D keys of build_pbp_bijection

Only the d-test of compute_tail_symbol enters the lookup. Its two
painted diagrams are stored without the label on the C or M side.
-/

noncomputable section
namespace DualPart.Counting.LegacyLookupBD
open BMSZ.Orbit SignatureCounts PBP.Legacy BMSZ.Construction

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ}

def bit (b : Bool) (τ : PBP) : Fin 2 :=
  if (if b then rawB τ else rawD τ true) = .d then 0 else 1

theorem bit_eq (h : OrbitInput (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    bit b t.val = t.val.selectedBit := by
  have ht := bd_tail h t.property
  rcases bd_cases t.ordinary_eq with ⟨rfl,hb⟩|⟨rfl,hd⟩
  · have hl := B_bound hb (mem_bdList.mp t.property).2
    rw [bit, PBP.selectedBit, selected_B hb hl]
    by_cases hm : missesB t.val t.val.cutB
    · rcases miss_B_values hm with he|he <;> simp [hm,he]
    · simp [hm]
  · have hl := ht.resolve_left (by simp [hd])
    rw [bit, PBP.selectedBit, selected_D hd hl.2, raw_D_result hl.2 true]
    by_cases hm : missesD t.val true
    · simp [hm, miss_D_value hm]
    · simp [hm]

/-- Input to the dictionary, with B interpreted as B plus. -/
abbrev Source (dp : DualPart) (b : Bool) (w : PPSet) := Paintings dp (bdLabel b) w

def tagged (t : Source dp b w) : BD dp b w := BD.pack rfl t

def down (h : OrbitInput (x :: dp) (bdLabel b)) (hw : w ∈ selections (x :: dp) (bdLabel b))
    (t : Source (x :: dp) b w) : Paintings dp (cmLabel b) w :=
  bdDescend h hw (tagged t)

/-- The fallback descent called without a selection argument does perform
the required B and D corrections on every selected source. -/
theorem descend_eq (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : Source (x :: dp) b w) :
    LegacyAC.descend t.val = some (down h hw t).val := by
  have hd := t.val.isDescent_descended
  have hs := bdDescend_shapes h hw (tagged t)
  rw [LegacyAC.descend, PBP.checkPaint_eq_some, PaintedYoungDiagram.onShape_eq_iff,
    PaintedYoungDiagram.onShape_eq_iff]
  refine ⟨?_, ⟨hs.1.trans hd.shapeP,?_⟩, hs.2.trans hd.shapeQ,?_⟩
  · have hn : t.val.γ ≠ .M := by rw [t.property.1]; cases b <;> decide
    rw [(down h hw t).property.1, PBP.nextType, dite_eq_right hn, t.property.1]
    cases b <;> rfl
  · intro i j hi
    cases b with
    | false =>
      rw [LegacyAC.left, show t.val.γ = .D from t.property.1]
      exact (D_cells h hw (tagged t) i j).1 hi
    | true =>
      have ht : t.val.γ = .Bplus := t.property.1
      rw [LegacyAC.left, ht]
      exact ((B_cells h hw (tagged t) i j).1 hi).trans
        (fallback_B ht hw ((mem_atSelection _ _ _ _).mpr t.property) i j).1.symm
  · intro i j hi
    cases b with
    | false =>
      rw [LegacyAC.right, show t.val.γ = .D from t.property.1]
      exact (D_cells h hw (tagged t) i j).2 hi
    | true =>
      have ht : t.val.γ = .Bplus := t.property.1
      rw [LegacyAC.right, ht]
      exact ((B_cells h hw (tagged t) i j).2 hi).trans
        (fallback_B ht hw ((mem_atSelection _ _ _ _).mpr t.property) i j).2.symm

def key (b : Bool) (τ υ : PBP) := ((υ.P,υ.Q),τ.signature,bit b τ)

def request (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅)
    (t : Source (x :: dp) b w) :=
  key b t.val (e (down h hw t)).val

theorem request_injective (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅) :
    Function.Injective (request h hw e) := by
  intro t u he
  simp only [request, key, Prod.mk.injEq] at he
  obtain ⟨⟨hp,hq⟩,hs,hb⟩ := he
  have hd : down h hw t = down h hw u := e.injective (Subtype.ext
    (PBP.ext'' ((e (down h hw t)).property.1.trans (e (down h hw u)).property.1.symm) hp hq))
  have hi := cor_10_10 h hw (a₁ := tagged t) (a₂ := tagged u)
  apply Subtype.ext
  change (tagged t).val = (tagged u).val
  apply congrArg Subtype.val
  apply hi
  change ((down h hw t).val,t.val.signature.1,t.val.signature.2,(tagged t).val.selectedBit) =
    ((down h hw u).val,u.val.signature.1,u.val.signature.2,(tagged u).val.selectedBit)
  rw [hd, hs, ← bit_eq h (tagged t), ← bit_eq h (tagged u)]
  exact congrArg (fun j ↦ ((down h hw u).val,u.val.signature.1,u.val.signature.2,j)) hb

def specialKey (h : OrbitInput (x :: dp) (bdLabel b)) :=
  request h (w := ∅) (by simp [selections]) (Equiv.refl _)

theorem specialKey_injective (h : OrbitInput (x :: dp) (bdLabel b)) :
    Function.Injective (specialKey h) :=
  request_injective h _ _

end DualPart.Counting.LegacyLookupBD
