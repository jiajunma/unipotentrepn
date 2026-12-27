import CombUnipotent.CountingProof.PaperPainting
import CombUnipotent.MYD.CheckPaint

/-! # What the original verify_drc checks

Shapes here have already passed the partition test. Trailing empty columns,
if any, contribute nothing. The raw procedure deletes an upper set of
letters only at the end of each string. Thus a low letter may conceal a
higher one. Testing monotonicity within each column is the exact repair.
-/

namespace PBP.LegacyVerify
open Redistribute

variable {D P Q : PaintedYoungDiagram} {γ : RootType} {i j k n : ℕ}

/-- Python rstrip on the first n characters, deleting all layers above k. -/
def trim (D : PaintedYoungDiagram) (j k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if (D.paint n j).layerOrd ≤ k then n+1 else trim D j k n

theorem trim_iff :
    i < trim D j k n ↔ ∃ u, i ≤ u ∧ u < n ∧ (D.paint u j).layerOrd ≤ k := by
  induction n with
  | zero => simp [trim]
  | succ n ih =>
    rw [trim]
    split
    · next h =>
      exact ⟨fun hi ↦ ⟨n,by omega,by omega,h⟩,fun ⟨u,hu,hn,_⟩ ↦ by omega⟩
    · next h =>
      rw [ih]
      constructor
      · rintro ⟨u,hu,hn,hk⟩
        exact ⟨u,hu,by omega,hk⟩
      · rintro ⟨u,hu,hn,hk⟩
        have : u ≠ n := by rintro rfl; contradiction
        exact ⟨u,hu,by omega,hk⟩

def height (D : PaintedYoungDiagram) (k j : ℕ) :=
  trim D j k (D.shape.colLen j)

def strips (D : PaintedYoungDiagram) : Prop :=
  ∀ k < 4, Antitone (height D k)

/-- The missing local condition. -/
def ordered (D : PaintedYoungDiagram) : Prop :=
  ∀ i u j, i ≤ u → (u,j) ∈ D.shape → (D.paint i j).layerOrd ≤ (D.paint u j).layerOrd

theorem height_iff (h : ordered D) :
    i < height D k j ↔ (i,j) ∈ D.shape ∧ (D.paint i j).layerOrd ≤ k := by
  rw [height,trim_iff]
  constructor
  · rintro ⟨u,hu,hn,hk⟩
    exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega),
      (h _ _ _ hu (YoungDiagram.mem_iff_lt_colLen.mpr hn)).trans hk⟩
  · rintro ⟨hi,hk⟩
    exact ⟨i,le_rfl,YoungDiagram.mem_iff_lt_colLen.mp hi,hk⟩

theorem monotone_iff (D : PaintedYoungDiagram) :
    D.layerMonotone ↔ strips D ∧ ordered D := by
  constructor
  · intro h
    have ho : ordered D := fun i u j hi hm ↦ h i j u j hi le_rfl hm
    refine ⟨?_,ho⟩
    intro k _ j l hj
    by_contra! hn
    obtain ⟨hm,hp⟩ := (height_iff ho).mp hn
    have hi := D.shape.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl,hj⟩) hm
    exact (lt_irrefl _ ((height_iff ho).mpr ⟨hi,(h _ _ _ _ le_rfl hj hm).trans hp⟩))
  · rintro ⟨hs,ho⟩ i j u l hi hj hm
    by_cases hk : (D.paint u l).layerOrd < 4
    · have hh := (height_iff ho).mpr ⟨hm,le_rfl⟩
      exact ((height_iff ho).mp (hi.trans_lt (hh.trans_le (hs _ hk hj)))).2
    · have : (D.paint i j).layerOrd ≤ 4 := by cases D.paint i j <;> decide
      omega

/-- Only the number of stars in each column is compared. -/
def dots (D : PaintedYoungDiagram) (j : ℕ) : Finset ℕ :=
  (Finset.range (D.shape.colLen j)).filter fun i ↦ D.paint i j = .dot

theorem mem_dots : i ∈ dots D j ↔ (i,j) ∈ D.shape ∧ D.paint i j = .dot := by
  simp [dots,YoungDiagram.mem_iff_lt_colLen]

theorem dots_range (h : ordered D) (j : ℕ) :
    dots D j = Finset.range (height D 0 j) := by
  ext i
  rw [mem_dots,Finset.mem_range,height_iff h]
  cases D.paint i j <;> simp [DRCSymbol.layerOrd]

theorem common_iff (hp : ordered P) (hq : ordered Q) :
    (∀ j, (dots P j).card = (dots Q j).card) ↔
    ∀ i j, ((i,j) ∈ P.shape ∧ P.paint i j = .dot) ↔
      ((i,j) ∈ Q.shape ∧ Q.paint i j = .dot) := by
  constructor
  · intro he i j
    have h := he j
    rw [dots_range hp,dots_range hq,Finset.card_range,Finset.card_range] at h
    rw [← mem_dots,← mem_dots,dots_range hp,dots_range hq,h]
  · intro he j
    exact congrArg Finset.card (Finset.ext fun i ↦ by rw [mem_dots,mem_dots,he])

/-- The tests in standalone.py, for a supported label on two shapes. -/
structure Raw (γ : RootType) (P Q : PaintedYoungDiagram) : Prop where
  left : ∀ i j, (i,j) ∈ P.shape → (P.paint i j).allowed γ .L
  right : ∀ i j, (i,j) ∈ Q.shape → (Q.paint i j).allowed γ .R
  counts : ∀ j, (dots P j).card = (dots Q j).card
  row_s : OneRow P Q .s
  row_r : OneRow P Q .r
  col_c_P : OneColumn P .c
  col_c_Q : OneColumn Q .c
  col_d_P : OneColumn P .d
  col_d_Q : OneColumn Q .d
  strip_P : strips P
  strip_Q : strips Q

theorem raw_of_pbp (τ : PBP) : Raw τ.γ τ.P τ.Q := by
  obtain ⟨hs,ho⟩ := (monotone_iff _).mp τ.mono_P
  obtain ⟨ht,hq⟩ := (monotone_iff _).mp τ.mono_Q
  exact ⟨τ.sym_P,τ.sym_Q,(common_iff ho hq).mpr τ.dot_match,τ.row_s,τ.row_r,τ.col_c_P,
    τ.col_c_Q,τ.col_d_P,τ.col_d_Q,hs,ht⟩

/-- No other extra condition is needed. -/
theorem paper_iff :
    PaperPair γ P Q ↔ Raw γ P Q ∧ ordered P ∧ ordered Q := by
  constructor
  · intro h
    obtain ⟨τ,⟨rfl,rfl,rfl⟩,_⟩ := paperPair_iff.mp h
    exact ⟨raw_of_pbp τ,((monotone_iff _).mp τ.mono_P).2,((monotone_iff _).mp τ.mono_Q).2⟩
  · rintro ⟨h,hp,hq⟩
    exact ⟨⟨P.paperCuts_iff.mpr ((monotone_iff P).mpr ⟨h.strip_P,hp⟩),
      fun _ _ _ a b ↦ (h.row_s _ .L .L _ _ a b).2,fun _ _ _ a b ↦ (h.row_r _ .L .L _ _ a b).2,
      h.col_c_P,h.col_d_P⟩,
      ⟨Q.paperCuts_iff.mpr ((monotone_iff Q).mpr ⟨h.strip_Q,hq⟩),
      fun _ _ _ a b ↦ (h.row_s _ .R .R _ _ a b).2,fun _ _ _ a b ↦ (h.row_r _ .R .R _ _ a b).2,
      h.col_c_Q,h.col_d_Q⟩,h.left,h.right,(common_iff hp hq).mp h.counts⟩

theorem strict_iff :
    (checkPaint γ P Q).isSome ↔ Raw γ P Q ∧ ordered P ∧ ordered Q := by
  rw [← paper_iff,Option.isSome_iff_exists]
  constructor
  · rintro ⟨τ,hτ⟩
    obtain ⟨rfl,rfl,rfl⟩ := (checkPaint_eq_some _ _ _ _).mp hτ
    exact τ.paperPair
  · intro h
    obtain ⟨τ,hτ,_⟩ := paperPair_iff.mp h
    exact ⟨τ,(checkPaint_eq_some _ _ _ _).mpr hτ⟩

theorem false_positive_iff (h : Raw γ P Q) :
    checkPaint γ P Q = none ↔ ¬ordered P ∨ ¬ordered Q := by
  rw [← not_and_or]
  simpa [h] using not_congr (strict_iff (γ := γ) (P := P) (Q := Q))

/-- It suffices to compare successive symbols in a column. -/
def steps (D : PaintedYoungDiagram) : Prop :=
  ∀ j i, (i+1,j) ∈ D.shape → (D.paint i j).layerOrd ≤ (D.paint (i+1) j).layerOrd

theorem steps_iff (D : PaintedYoungDiagram) : steps D ↔ ordered D := by
  constructor
  · intro h i u j hi hm
    induction hi with
    | refl => exact le_rfl
    | @step v hv ih =>
      have he : (v,j) ∈ D.shape := D.shape.isLowerSet
        (Prod.mk_le_mk.mpr ⟨Nat.le_succ _,le_rfl⟩) hm
      exact (ih he).trans (h j v hm)
  · exact fun ho j i hm ↦ ho _ _ _ (Nat.le_succ i) hm

theorem repair_iff :
    (Raw γ P Q ∧ steps P ∧ steps Q) ↔ ∃! τ : PBP, τ.γ = γ ∧ τ.P = P ∧ τ.Q = Q := by
  rw [steps_iff,steps_iff,← paper_iff,paperPair_iff]

end PBP.LegacyVerify
