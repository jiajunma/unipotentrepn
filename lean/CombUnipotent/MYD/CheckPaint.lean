import CombUnipotent.Finiteness

/-!
# Finite verification of a painted bipartition (BMSZ, Definition 3.1)

The universal row and column tests in PBP are equivalent to checking pairs
of cells in the two finite shapes. A successful check constructs the proof
fields of PBP, so a computed descent can be used by the existing API.
-/

namespace PaintedYoungDiagram

/-- Restrict a candidate paint to the specified shape. -/
def onShape (μ : YoungDiagram) (f : ℕ → ℕ → DRCSymbol) : PaintedYoungDiagram where
  shape := μ
  paint i j := if (i, j) ∈ μ then f i j else .dot
  paint_outside _ _ h := if_neg h

theorem onShape_eq_iff (D : PaintedYoungDiagram) (μ : YoungDiagram) (f : ℕ → ℕ → DRCSymbol) :
    D = onShape μ f ↔ D.shape = μ ∧ ∀ i j, (i, j) ∈ D.shape → D.paint i j = f i j := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ h ↦ if_pos h⟩
  · rintro ⟨h, hp⟩
    subst μ
    refine ext' rfl ?_
    funext i j
    by_cases hm : (i,j) ∈ D.shape
    · exact (hp i j hm).trans (if_pos hm).symm
    · exact (D.paint_outside _ _ hm).trans (if_neg hm).symm

abbrev Symbols (D : PaintedYoungDiagram) (γ : RootType) (s : Side) : Prop :=
  ∀ a ∈ D.shape.cells, (D.paint a.1 a.2).allowed γ s

abbrev Layers (D : PaintedYoungDiagram) : Prop :=
  ∀ a ∈ D.shape.cells, ∀ b ∈ D.shape.cells, a ≤ b →
    (D.paint a.1 a.2).layerOrd ≤ (D.paint b.1 b.2).layerOrd

abbrev Column (D : PaintedYoungDiagram) (x : DRCSymbol) : Prop :=
  ∀ a ∈ D.shape.cells, ∀ b ∈ D.shape.cells, a.2 = b.2 →
    D.paint a.1 a.2 = x → D.paint b.1 b.2 = x → a.1 = b.1

theorem layers_iff (D : PaintedYoungDiagram) : D.Layers ↔ D.layerMonotone := by
  constructor
  · intro h i j k l hi hj hm
    have hle := Prod.mk_le_mk.mpr (And.intro hi hj)
    exact h (i,j) (D.shape.isLowerSet hle hm) (k,l) hm hle
  · intro h a _ b hb hab
    exact h _ _ _ _ hab.1 hab.2 hb

theorem cell_of_ne_dot (D : PaintedYoungDiagram) {x : DRCSymbol} (hx : x ≠ .dot)
    {i j : ℕ} (h : D.paint i j = x) : (i,j) ∈ D.shape.cells := by
  by_contra hn
  exact hx (h.symm.trans (D.paint_outside i j hn))

theorem column_iff (D : PaintedYoungDiagram) (x : DRCSymbol) (hx : x ≠ .dot) :
    D.Column x ↔ ∀ j i k, D.paint i j = x → D.paint k j = x → i = k := by
  constructor
  · intro h j i k hi hk
    exact h (i,j) (D.cell_of_ne_dot hx hi) (k,j) (D.cell_of_ne_dot hx hk) rfl hi hk
  · rintro h ⟨i,j⟩ _ ⟨k,l⟩ _ (he : j = l)
    subst l
    exact h j i k

end PaintedYoungDiagram

namespace PBP

variable (γ : RootType) (P Q : PaintedYoungDiagram)

abbrev Dots : Prop :=
  ∀ a ∈ P.shape.cells ∪ Q.shape.cells,
    (a ∈ P.shape.cells ∧ P.paint a.1 a.2 = .dot) ↔
    (a ∈ Q.shape.cells ∧ Q.paint a.1 a.2 = .dot)

abbrev Row (x : DRCSymbol) : Prop :=
  ∀ a ∈ P.shape.cells ∪ Q.shape.cells, ∀ b ∈ P.shape.cells ∪ Q.shape.cells,
    ∀ s ∈ ({Side.L, .R} : Finset Side), ∀ t ∈ ({Side.L, .R} : Finset Side), a.1 = b.1 →
      paintBySide P Q s a.1 a.2 = x → paintBySide P Q t b.1 b.2 = x →
        s = t ∧ a.2 = b.2

theorem row_iff (x : DRCSymbol) (hx : x ≠ .dot) :
    Row P Q x ↔ ∀ i s t j k, paintBySide P Q s i j = x →
      paintBySide P Q t i k = x → s = t ∧ j = k := by
  have hm (s : Side) {i j : ℕ} (h : paintBySide P Q s i j = x) :
      (i,j) ∈ P.shape.cells ∪ Q.shape.cells := by
    cases s
    · exact Finset.mem_union_left _ (P.cell_of_ne_dot hx h)
    · exact Finset.mem_union_right _ (Q.cell_of_ne_dot hx h)
  have hs (s : Side) : s ∈ ({Side.L, .R} : Finset Side) := by cases s <;> simp
  constructor
  · intro h i s t j k hj hk
    exact h (i,j) (hm s hj) (i,k) (hm t hk) s (hs s) t (hs t) rfl hj hk
  · rintro h ⟨i,j⟩ _ ⟨l,k⟩ _ s _ t _ (he : i = l)
    subst l
    exact h i s t j k

/-- Exactly the PBP conditions, on finite sets. -/
abbrev Legal : Prop :=
  P.Symbols γ .L ∧ Q.Symbols γ .R ∧ Dots P Q ∧ P.Layers ∧ Q.Layers ∧
  Row P Q .s ∧ Row P Q .r ∧ P.Column .c ∧ Q.Column .c ∧ P.Column .d ∧ Q.Column .d

set_option synthInstance.maxSize 1024 in
instance : Decidable (Legal γ P Q) := by
  unfold Legal PaintedYoungDiagram.Symbols Dots PaintedYoungDiagram.Layers Row
    PaintedYoungDiagram.Column
  infer_instance

/-- Convert the finite checks to the original universally quantified conditions. -/
def ofLegal (h : Legal γ P Q) : PBP := by
  refine ⟨γ, P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals obtain ⟨hp, hq, hd, hmp, hmq, hs, hr, hpc, hqc, hpd, hqd⟩ := h
  · exact fun i j ↦ hp (i,j)
  · exact fun i j ↦ hq (i,j)
  · exact fun i j ↦ ⟨fun ha ↦ (hd (i,j) (Finset.mem_union_left _ ha.1)).mp ha,
      fun ha ↦ (hd (i,j) (Finset.mem_union_right _ ha.1)).mpr ha⟩
  · exact P.layers_iff.mp hmp
  · exact Q.layers_iff.mp hmq
  · exact (row_iff P Q .s (by decide)).mp hs
  · exact (row_iff P Q .r (by decide)).mp hr
  · exact (P.column_iff .c (by decide)).mp hpc
  · exact (Q.column_iff .c (by decide)).mp hqc
  · exact (P.column_iff .d (by decide)).mp hpd
  · exact (Q.column_iff .d (by decide)).mp hqd
theorem legal_of_pbp (τ : PBP) : Legal τ.γ τ.P τ.Q :=
  ⟨fun _ ↦ τ.sym_P _ _, fun _ ↦ τ.sym_Q _ _, fun _ _ ↦ τ.dot_match _ _,
    τ.P.layers_iff.mpr τ.mono_P, τ.Q.layers_iff.mpr τ.mono_Q,
    (row_iff _ _ .s (by decide)).mpr τ.row_s, (row_iff _ _ .r (by decide)).mpr τ.row_r,
    (τ.P.column_iff .c (by decide)).mpr τ.col_c_P, (τ.Q.column_iff .c (by decide)).mpr τ.col_c_Q,
    (τ.P.column_iff .d (by decide)).mpr τ.col_d_P, (τ.Q.column_iff .d (by decide)).mpr τ.col_d_Q⟩

/-- An executable constructor, rejecting exactly the illegal paintings. -/
def checkPaint (γ : RootType) (P Q : PaintedYoungDiagram) : Option PBP :=
  if h : Legal γ P Q then some (ofLegal γ P Q h) else none

theorem checkPaint_eq_some (τ : PBP) :
    checkPaint γ P Q = some τ ↔ τ.γ = γ ∧ τ.P = P ∧ τ.Q = Q := by
  constructor
  · unfold checkPaint
    split
    · intro he
      obtain rfl := Option.some.inj he
      exact ⟨rfl, rfl, rfl⟩
    · simp
  · rintro ⟨rfl, rfl, rfl⟩
    rw [checkPaint, dif_pos τ.legal_of_pbp]
    rfl

end PBP
