import CombUnipotent.CountingProof.SelectedTail
import CombUnipotent.MYD.EndpointFailure

/-!
# Exactly which type D partitions exhibit an endpoint collision?

On the special shapes the first three rows determine the answer. To
construct a witness, fill each nonempty excess with r's followed by c,
reserving the bottom of the first column for d.
-/

namespace PBP

/-- The shape inequalities used for the exceptional endpoint painting. -/
structure EndpointShape (P Q : YoungDiagram) : Prop where
  bound : ∀ j, Q.colLen j ≤ P.colLen j
  interlace : ∀ j, P.colLen (j+1) ≤ Q.colLen j + 1
  second : P.colLen 1 = Q.colLen 0 + 1
  gap : Q.colLen 0 + 3 ≤ P.colLen 0

namespace EndpointShape
open Redistribute
variable {P Q : YoungDiagram} {i j k : ℕ} (h : EndpointShape P Q)

/-- Height after reserving the bottom cell of the first column for d. -/
def cut (P : YoungDiagram) (j : ℕ) := P.colLen j - (if j = 0 then 1 else 0)

include h in
theorem cut_anti : Antitone (cut P) := by
  intro u v huv
  by_cases hv : v = 0
  · have : u = v := by omega
    rw [this]
  have he := h.second
  have hg := h.gap
  have h₁ := P.colLen_anti 1 v (by omega)
  have hu := P.colLen_anti u v huv
  rcases eq_or_ne u 0 with rfl | h'
  · simp [cut,hv]
    omega
  · simpa [cut,hv,h'] using hu

/-- The left painting. Each nonempty excess ends in c, with the
reserved d appended in the first column. -/
def left (P Q : YoungDiagram) : PaintedYoungDiagram :=
  .onShape P fun i j ↦
    if i < Q.colLen j then .dot
    else if i+1 < cut P j then .r
    else if i+1 = cut P j then .c
    else .d

def right (Q : YoungDiagram) : PaintedYoungDiagram := ⟨Q,fun _ _ ↦ .dot,fun _ _ _ ↦ rfl⟩

include h in
theorem dots (i j : ℕ) :
    ((i,j) ∈ P ∧ (left P Q).paint i j = .dot) ↔ (i,j) ∈ Q := by
  have hb := h.bound j
  simp only [left, PaintedYoungDiagram.onShape, YoungDiagram.mem_iff_lt_colLen]
  split_ifs <;> simp <;> omega

include h in
theorem mono : (left P Q).layerMonotone := by
  intro i j u v hi hj hm
  have h₁ : (i,j) ∈ P := P.isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) hm
  have h₂ : (u,v) ∈ P := hm
  have hc := h.cut_anti hj
  have hq := Q.colLen_anti j v hj
  simp only [left, PaintedYoungDiagram.onShape, h₁, h₂, ↓reduceIte]
  split_ifs <;> simp [DRCSymbol.layerOrd] <;> omega

theorem no_s (P Q : YoungDiagram) (i j : ℕ) : (left P Q).paint i j ≠ .s := by
  simp only [left, PaintedYoungDiagram.onShape]
  split_ifs <;> simp

theorem at_r (hr : (left P Q).paint i j = .r) :
    Q.colLen j ≤ i ∧ i + 1 < P.colLen j := by
  simp only [left, PaintedYoungDiagram.onShape] at hr
  unfold cut at hr
  split_ifs at hr <;> omega

include h in
theorem row_r : NoRepeat (left P Q) .r := by
  intro i j k hj hk
  have h₁ := at_r hj
  have h₂ := at_r hk
  rcases lt_trichotomy j k with h' | h' | h'
  · have := P.colLen_anti (j+1) k h'
    have := h.interlace j
    omega
  · exact h'
  · have := P.colLen_anti (k+1) j h'
    have := h.interlace k
    omega

theorem at_c (hc : (left P Q).paint i j = .c) : i + 1 = cut P j := by
  simp only [left, PaintedYoungDiagram.onShape] at hc
  split_ifs at hc
  assumption

theorem at_d (hd : (left P Q).paint i j = .d) : i + 1 = P.colLen j := by
  simp only [left, PaintedYoungDiagram.onShape, YoungDiagram.mem_iff_lt_colLen, cut] at hd
  split_ifs at hd <;> omega

/-- The exceptional witness. -/
def painting : PBP where
  γ := .D
  P := left P Q
  Q := right Q
  sym_P _ _ _ := trivial
  sym_Q _ _ _ := rfl
  dot_match i j := (h.dots i j).trans (and_iff_left rfl).symm
  mono_P := h.mono
  mono_Q _ _ _ _ _ _ _ := le_rfl
  row_s := row_left (fun i j _ hs _ ↦ (no_s P Q i j hs).elim) (fun _ _ ↦ by simp [right])
  row_r := row_left h.row_r (fun _ _ ↦ by simp [right])
  col_c_P _ _ _ hc hc' := Nat.succ.inj ((at_c hc).trans (at_c hc').symm)
  col_c_Q _ _ _ hc _ := by cases hc
  col_d_P _ _ _ hd hd' := Nat.succ.inj ((at_d hd).trans (at_d hd').symm)
  col_d_Q _ _ _ hd _ := by cases hd

/-- The construction satisfies the endpoint test. -/
theorem endpoint : h.painting.endpointD := by
  have hg := h.gap
  have hs := h.second
  have hq := Q.colLen_anti 0 1 (by decide)
  refine ⟨h.second,?_,?_,.inr ?_⟩ <;>
    simp only [painting, left, PaintedYoungDiagram.onShape, YoungDiagram.mem_iff_lt_colLen,
      cut, hs, Nat.add_sub_cancel] <;> split_ifs <;> first | rfl | omega

/-- The intervening c is in the penultimate cell. -/
theorem excess : .c ∈ h.painting.excessD := by
  have hg := h.gap
  apply excessD_mem.mpr
  change ∃ k, Q.colLen 0 ≤ k ∧ k < P.colLen 0 ∧ (left P Q).paint k 0 = .c
  refine ⟨P.colLen 0 - 2,by omega,by omega,?_⟩
  simp only [left, PaintedYoungDiagram.onShape, YoungDiagram.mem_iff_lt_colLen, cut]
  split_ifs <;> first | rfl | omega

end EndpointShape

/-- Every excluded painting needs at least three excess cells, since the
first and last cells have to differ from the intervening c. -/
theorem endpoint_gap {τ : PBP} (hg : τ.γ = .D) (he : τ.endpointD) (hc : .c ∈ τ.excessD) :
    τ.Q.shape.colLen 0 + 3 ≤ τ.P.shape.colLen 0 := by
  obtain ⟨k,h⟩ := endpointMove_exists hg he hc
  have hk := YoungDiagram.mem_iff_lt_colLen.mp (τ.P.cell_of_ne_dot (by decide) h.inside)
  have hn : k ≠ τ.P.shape.colLen 0 - 1 := by
    intro e
    have hp := h.inside
    rw [e] at hp
    rcases he.2.2.2 with hr | hd <;> simp [hp] at *
  have := h.lt
  omega

end PBP

namespace DualPart
open PBP
variable {dp : DualPart} {w : PPSet}

/-- Special D columns, including the zero columns after the last row. -/
theorem endpoint_columns (dp : DualPart) (j : ℕ) :
    (shapes dp .D ∅).1.colLen j = (row dp (2*j+1) + 1) / 2 ∧
    (shapes dp .D ∅).2.colLen j = (row dp (2*j+2) - 1) / 2 := by
  have hh (k : ℕ) := shapes_pair dp .D ∅ k
  simp [leftSlot, rightSlot, oddRows, pairHeights, RootType.pairStart] at hh
  refine ⟨?_,(hh j).2⟩
  cases j with
  | zero => exact shapes_first_D dp ∅
  | succ j => simpa [mul_add, Nat.add_assoc] using (hh j).1

/-- The remaining columns impose no extra restrictions on the witness. -/
theorem endpoint_interlace (dp : DualPart) (j : ℕ) :
    (shapes dp .D ∅).2.colLen j ≤ (shapes dp .D ∅).1.colLen j ∧
    (shapes dp .D ∅).1.colLen (j+1) ≤ (shapes dp .D ∅).2.colLen j + 1 := by
  rw [(endpoint_columns _ _).1, (endpoint_columns _ _).2, (endpoint_columns _ _).1]
  have := row_le dp (show 2*j+1 ≤ 2*j+2 by omega)
  have := row_le dp (show 2*j+2 ≤ 2*(j+1)+1 by omega)
  omega

/-- For every primitive selection in Construction the shapes come from the
empty selection, so the two height conditions are necessary and sufficient. -/
theorem endpoint_excess_iff_heights (hw : w.IsPrimitiveFor .D (row dp)) :
    (∃ τ : PBP, (τ,w) ∈ extended dp .D ∧ τ.endpointD ∧ .c ∈ τ.excessD) ↔
    (shapes dp .D ∅).1.colLen 1 = (shapes dp .D ∅).2.colLen 0 + 1 ∧
    (shapes dp .D ∅).2.colLen 0 + 3 ≤ (shapes dp .D ∅).1.colLen 0 := by
  constructor
  · rintro ⟨τ,ht,he,hc⟩
    obtain ⟨_,hg,hp,hq⟩ := (mem_extended _ _ _ _).mp ht
    rw [← hp,← hq]
    exact ⟨he.1,endpoint_gap hg he hc⟩
  · rintro ⟨hs,hg⟩
    have h : EndpointShape (shapes dp .D ∅).1 (shapes dp .D ∅).2 :=
      ⟨fun j ↦ (endpoint_interlace dp j).1,fun j ↦ (endpoint_interlace dp j).2,hs,hg⟩
    exact ⟨h.painting,(mem_extended _ _ _ _).mpr ⟨hw,rfl,rfl,rfl⟩,h.endpoint,h.excess⟩

/-- The exact row criterion for every admissible choice. The partition
may even be empty. Rows are numbered starting at one and padded by zeros. -/
theorem endpoint_excess_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp)) :
    (∃ τ : PBP, (τ,w) ∈ extended dp .D ∧ τ.endpointD ∧ .c ∈ τ.excessD) ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1 := by
  rw [endpoint_excess_iff_heights hw, (special_first_D dp).1, (special_first_D dp).2,
    (endpoint_columns dp 1).1]
  change (row dp 3 + 1) / 2 = (row dp 2 - 1) / 2 + 1 ∧
    (row dp 2 - 1) / 2 + 3 ≤ (row dp 1 + 1) / 2 ↔ _
  have h₁ := row_le dp (show 1 ≤ 2 by decide)
  have h₂ := row_le dp (show 2 ≤ 3 by decide)
  by_cases hh : 0 < row dp 3
  · have h₃ : row dp 3 % 2 = 1 := hg.mod_row hh
    have h₄ : row dp 2 % 2 = 1 := hg.mod_row (hh.trans_le h₂)
    have h₅ : row dp 1 % 2 = 1 := hg.mod_row ((hh.trans_le h₂).trans_le h₁)
    omega
  · omega

/-- The rows that give a double fibre already give one at epsilon zero. -/
theorem endpoint_double_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp)) :
    (∃ z υ, Nat.card (EndpointFibre dp w z 0 υ) = 2) ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1 := by
  rw [← endpoint_excess_iff_rows hg hw]
  constructor
  · rintro ⟨z,υ,hd⟩
    obtain ⟨t,he,hc⟩ := (endpoint_fibre_two_iff _ _ _ _ _).mp hd
    exact ⟨t.val,t.property.1.1,he,hc⟩
  · rintro ⟨τ,ht,he,hc⟩
    obtain ⟨υ,hτ,_⟩ := endpointDescent_existsUnique ((mem_extended _ _ _ _).mp ht).2.1
    exact ⟨τ.signature,υ,(endpoint_fibre_two_iff _ _ _ _ _).mpr
      ⟨⟨τ,⟨ht,rfl,endpoint_epsilon_zero he hc⟩,hτ⟩,he,hc⟩⟩

theorem endpoint_allowed_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp)) :
    (∀ τ : PBP, (τ,w) ∈ extended dp .D → τ.endpointD → .c ∉ τ.excessD) ↔
      row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2 := by
  have h₁ := row_le dp (show 1 ≤ 2 by decide)
  have h₂ := row_le dp (show 2 ≤ 3 by decide)
  have hn : ¬(row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1) ↔
      row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2 := by
    by_cases hp : 0 < row dp 2
    · have := hg.mod_row hp
      have := hg.mod_row (hp.trans_le h₁)
      omega
    · omega
  rw [← hn, ← endpoint_excess_iff_rows hg hw]
  simp only [not_exists,not_and]

/-- Exact validity range of printed (3.14) over all signatures and both
values of epsilon. No rows beyond the first three enter the criterion. -/
theorem endpoint_injective_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp)) :
    (∀ z e, ∀ τ σ υ : PBP, EndpointSource dp w z e τ → EndpointSource dp w z e σ →
      τ.EndpointDescent υ → σ.EndpointDescent υ → τ = σ) ↔
      row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2 := by
  rw [← endpoint_allowed_iff_rows hg hw]
  constructor
  · intro h τ ht
    exact (endpoint_injective_iff dp w τ.signature τ.epsilon).mp
      (h _ _) τ ⟨ht,rfl,rfl⟩
  · intro h z e
    exact (endpoint_injective_iff dp w z e).mpr fun τ ht ↦ h τ ht.1

end DualPart
