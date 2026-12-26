import CombUnipotent.Cell.EvenStab

/-! # Restriction tests on the actual stabilizer with no ambient factor of two -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

namespace Component

/-- Test against the restriction of the full label. On a split
diagonal this computes the sum of the two branch multiplicities. -/
def direct (c : Component) (P : Pair) : ℕ :=
  if h : P.1.card + P.2.card = c.S.rank then
    inducedMultiplicity c.subgroup.subtype 1
      (Wreath.label (c.S.chart h) (part P.1) (part P.2))
  else 0

theorem direct_eq (c : Component) (P : Pair) :
    c.direct P = c.S.mult P.1 P.2 + if c.bothOrders then c.S.mult P.2 P.1 else 0 := by
  unfold direct
  split
  · next h =>
    let e := c.S.chart h
    let f := (sumComm _ _).trans e
    rw [subgroup_iff,
      mult_eq c.S P.1 P.2 e (part P.1) (part P.2) (part_eq _) (part_eq _),
      mult_eq c.S P.2 P.1 f (part P.2) (part P.1) (part_eq _) (part_eq _),
      mult_same_char _ _ _ _ (switch_label e f (part P.1) (part P.2))]
  · next h =>
    rw [mult_zero _ _ _ h,mult_zero _ _ _ (by omega)]
    simp

def truncated (c : Component) (P : Pair) : ℕ := if c.test P then c.direct P else 0

theorem count_eq (c : Component) (P : Pair) :
    c.count P = if c.test P then c.S.mult P.1 P.2 else 0 := rfl

theorem truncated_eq (c : Component) (P : Pair) :
    c.truncated P = c.count P + if c.bothOrders then c.count P.swap else 0 := by
  rw [truncated,direct_eq,count_eq,count_eq]
  by_cases h : c.bothOrders
  · have he : c.test P.swap ↔ c.test P := accept_swap h.1 P
    simp only [h,he,ite_true,Prod.fst_swap,Prod.snd_swap]
    split <;> simp
  · simp [h]

theorem count_one (c : Component) (P : Pair) (h : c.count P = 1) : c.test P := by
  rw [count_eq] at h
  split at h
  · assumption
  · contradiction

end Component

open Analysis (Kind)
open DualPart Orbit

variable {xs : DualPart} {s : Kind} {γ : RootType}

theorem B_truncated (h : DualOrbit xs (root s)) (P : Pair) :
    (Bpart xs s).truncated P = if Bad.shapes (badDiagram h) = P then 1 else 0 := by
  have hn : ¬(Bpart xs s).bothOrders := by
    simp [Component.bothOrders,Bpart,badBoard]
    intro he
    simp [he]
  rw [Component.truncated_eq,ite_eq_right hn,add_zero]
  exact bad_mult h.gl_sorted (Bad.valid_gl h) _

def goodComponent (xs : DualPart) (γ : RootType) : Component :=
  ⟨goodBoard xs γ,xs,oddRows γ⟩

def ordered (xs : DualPart) (γ : RootType) (P : Pair) :=
  ∃ w : Selected xs γ, shapes xs γ w.val = P

def occurs (xs : DualPart) (γ : RootType) (P : Pair) :=
  ∃ w : Selected xs γ, SameLabel (fullGroup γ) (shapes xs γ w.val) P

theorem occurs_iff (xs : DualPart) (γ : RootType) (P : Pair) :
    occurs xs γ P ↔ ordered xs γ P ∨ fullGroup γ = false ∧ ordered xs γ P.swap := by
  cases hf : fullGroup γ <;>
    simp [occurs,ordered,SameLabel,same_unordered,hf,exists_or]

theorem both_iff (h : OrbitInput xs γ) :
    (goodComponent xs γ).bothOrders ↔ γ = .D ∧ xs ≠ [] := by
  have := h.length_D
  cases γ <;> simp [goodComponent,Component.bothOrders,goodBoard,fullGroup,oddRows] at *
  change 2 ≤ xs.length ↔ xs ≠ []
  rw [← List.length_pos_iff]
  omega

theorem M_exchange (h : OrbitInput xs .M) (P : Pair) :
    ordered xs .M P.swap ↔ ordered xs .M P := by
  constructor
  · rintro ⟨w,he⟩
    exact ⟨opposite w,(complement_swap h.parity _).trans
      ((congrArg Prod.swap he).trans (Prod.swap_swap _))⟩
  · rintro ⟨w,rfl⟩
    exact ⟨opposite w,complement_swap h.parity _⟩

theorem D_disjoint (h : OrbitInput xs .D) (hn : xs ≠ []) (P : Pair) :
    ¬(ordered xs .D P ∧ ordered xs .D P.swap) := by
  rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
  have he := congrArg (fun p : Pair ↦ p.1.colLen 0) hv
  exact (left_higher_D h hn v.val u.val).ne he.symm

theorem D_empty (h : OrbitInput [] .D) (w : Selected [] .D) :
    shapes [] .D w.val = (⊥,⊥) := by
  rw [← selected_end h w]
  have he := initial_iff.mp (selectedChain h w).start
  have hz : singleRow 0 = ⊥ := Pieri.rows_ext fun j ↦ by simp [singleRow_len,empty_len]
  exact he.trans (Prod.ext hz rfl)

theorem ordered_swap (h : OrbitInput xs γ) (ho : fullGroup γ = false)
    (hn : ¬(γ = .D ∧ xs ≠ [])) (P : Pair) : ordered xs γ P.swap → ordered xs γ P := by
  cases γ with
  | D =>
    have he : xs = [] := by by_contra hh; exact hn ⟨rfl,hh⟩
    subst xs
    rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    rw [D_empty h] at hw ⊢
    exact (congrArg Prod.swap hw).trans (Prod.swap_swap _)
  | M => exact (M_exchange h P).mp
  | _ => contradiction

theorem good_truncated (h : OrbitInput xs γ) (P : Pair) :
    (goodComponent xs γ).truncated P = if occurs xs γ P then 1 else 0 := by
  have he (Q : Pair) : (goodComponent xs γ).count Q =
      if ordered xs γ Q then 1 else 0 := (good_mult h Q).trans (if_congr Iff.rfl rfl rfl)
  rw [Component.truncated_eq,he,he]
  simp only [both_iff h,occurs_iff]
  by_cases hd : γ = .D ∧ xs ≠ []
  · obtain ⟨rfl,hn⟩ := hd
    have := D_disjoint h hn P
    simp only [hn,ne_eq,not_false_eq_true,and_self,ite_true,fullGroup,true_and]
    split_ifs <;> first | rfl | tauto
  rw [ite_eq_right hd,add_zero]
  exact if_congr (or_iff_left_of_imp (fun he ↦ ordered_swap h he.1 hd _ he.2)).symm rfl rfl

theorem G_truncated (h : DualOrbit xs (root s)) (P : Pair) :
    (Gpart xs s).truncated P = if occurs (good xs s) (root s) P then 1 else 0 :=
  good_truncated h.good P

end

end BMSZ.Counting.Symbols
