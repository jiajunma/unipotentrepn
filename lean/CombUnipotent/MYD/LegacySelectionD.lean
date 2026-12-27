import CombUnipotent.MYD.LegacySelection
import CombUnipotent.MYD.DescentTotal
import CombUnipotent.CountingProof.BCells

/-!
# Exactly when an explicit selection changes the D descent

A wrong selection bit can only suppress the genuine correction. For the
selected case the penultimate box detects every loss, even when the last
box already has the required letter.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection
open DualPart DualPart.Counting

variable {τ : PBP} {w : PPSet} {dp : DualPart} {x k : ℕ}

def penultimate (τ : PBP) : Prop :=
  let i := τ.P.shape.colLen 1 - 2
  τ.P.paint i 0 = .r ∨ τ.P.paint i 0 = .c

/-- A positive test of type (b) forces the long second column. -/
theorem long_of_test (hd : τ.γ = .D) (hm : 2 ≤ τ.P.shape.colLen 1)
    (hc : penultimate τ) : τ.has23_D := by
  by_contra hn
  unfold PBP.has23_D at hn
  have hq : (τ.P.shape.colLen 1 - 2,0) ∈ τ.Q.shape :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hp := ((τ.dot_match _ _).mpr ⟨hq,τ.Q_all_dot_of_D hd _ _ hq⟩).2
  simp [penultimate,hp] at hc

/-- The naive penultimate cell cannot already contain r. -/
theorem naive_ne_r (hm : 2 ≤ τ.P.shape.colLen 1) (hc : penultimate τ) :
    τ.descentPaintL_DC (τ.P.shape.colLen 1 - 2) 0 ≠ .r := by
  let i := τ.P.shape.colLen 1 - 2
  have hi : (i,1) ∈ τ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by unfold i; omega)
  have hn : τ.P.paint i 1 ≠ .r := by
    intro hr
    change τ.P.paint i 0 = .r ∨ τ.P.paint i 0 = .c at hc
    rcases hc with ha|ha
    · exact Nat.zero_ne_one (τ.row_r i .L .L 0 1 ha hr).2
    · have h := τ.mono_P i 0 i 1 le_rfl (by decide) hi
      simp [ha,hr,DRCSymbol.layerOrd] at h
  change τ.descentPaintL_DC i 0 ≠ .r
  unfold PBP.descentPaintL_DC
  split
  · decide
  · exact hn

theorem explicit_long (hs : τ.has23_D) (hk : k ∉ w) (i j : ℕ) :
    leftD τ w k i j = τ.descentPaintL_DC i j := by
  have hf : ¬τ.r2_eq_r3_D := by
    unfold PBP.r2_eq_r3_D
    unfold PBP.has23_D at hs
    omega
  simp [leftD,hf,hk]

theorem explicit_short (hd : τ.γ = .D) (hs : ¬τ.has23_D) (hk : k ∈ w) (i j : ℕ) :
    leftD τ w k i j = τ.descentPaintL_DC i j := by
  have hf : ¬(2 ≤ τ.P.shape.colLen 1 ∧ penultimate τ) :=
    fun h ↦ hs (long_of_test hd h.1 h.2)
  unfold penultimate at hf
  simp only [leftD]
  split_ifs <;> grind

def missedD (τ : PBP) (w : PPSet) (k : ℕ) : Prop :=
  (0 ∉ w ∧ k ∈ w ∧ τ.correctD) ∨ (0 ∈ w ∧ k ∉ w ∧ penultimate τ)

theorem agreesD (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w)
    (hm : ¬missedD t.val w k) (i j : ℕ) :
    leftD t.val w k i j = leftD t.val w 0 i j := by
  have hd : t.val.γ = .D := t.dPaint.property.1
  have he := D_has23_iff h hw t
  by_cases hz : 0 ∈ w
  · by_cases hk : k ∈ w
    · simp [leftD,hz,hk]
    have hf : ¬penultimate t.val := fun ht ↦ hm (.inr ⟨hz,hk,ht⟩)
    rw [explicit_long (he.mpr hz) hk]
    simp [penultimate] at hf
    simp [leftD,hz,hf]
  · by_cases hk : k ∈ w
    · have hn := mt he.mp hz
      have hf : ¬t.val.correctD := fun ht ↦ hm (.inl ⟨hz,hk,ht⟩)
      rw [explicit_short hd hn hk,fallback h hw t,← PBP.nextPaintP_D_eq_full hd hn]
      simp [PBP.nextPaintP,hd,hf]
    · simp [leftD,hz,hk]
      split_ifs <;> grind

def changedD (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (k : ℕ) : Prop :=
  let out := (bdDescend h hw t).val
  ∃ i j, (i,j) ∈ out.P.shape ∧ leftD t.val w k i j ≠ out.P.paint i j

theorem changedD_iff (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (k : ℕ) :
    changedD h hw t k ↔ missedD t.val w k := by
  have hd : t.val.γ = .D := t.dPaint.property.1
  have he := D_has23_iff h hw t
  have mem : ∀ i < t.val.P.shape.colLen 1, (i,0) ∈ (bdDescend h hw t).val.P.shape := by
    intro i hi
    rw [(bdDescend_shapes h hw t).1,t.val.isDescent_descended.shapeP,PBP.nextShapeP,hd]
    simpa [PBP.descentSide,YoungDiagram.mem_shiftLeft,YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_shiftLeft] using hi
  constructor
  · rintro ⟨i,j,hi,hne⟩
    by_contra hm
    exact hne ((agreesD h hw t hm i j).trans (fixed_cells h hw t i j hi).symm)
  · rintro (⟨hz,hk,hc⟩|⟨hz,hk,hc⟩)
    · have hn := mt he.mp hz
      have hp : t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 := hc.1
      let i := t.val.P.shape.colLen 1 - 1
      have hi := mem i (by unfold i; omega)
      have ha : t.val.descentPaintL_DC i 0 = .c :=
        ((t.val.naive_D hd i 0).1).symm.trans (PBP.correctD_recolor hd hc).cell
      refine ⟨i,0,hi,?_⟩
      rw [explicit_short hd hn hk,(D_cells h hw t i 0).1 hi,
        ← PBP.nextPaintP_D_eq_full hd hn,ha]
      simp [PBP.nextPaintP,hd,hc,i]
    · have hs := he.mpr hz
      have hp : 2 ≤ t.val.P.shape.colLen 1 := by unfold PBP.has23_D at hs; omega
      let i := t.val.P.shape.colLen 1 - 2
      have hi := mem i (by unfold i; omega)
      refine ⟨i,0,hi,?_⟩
      rw [explicit_long hs hk,fixed_cells h hw t i 0 hi]
      have hn := naive_ne_r hp hc
      unfold penultimate at hc
      simpa [i,leftD,hz,hp,hc] using hn

end BMSZ.Construction.LegacySelection
