import CombUnipotent.MYD.LegacyILS
import CombUnipotent.MYD.CycleTransport
import CombUnipotent.MYD.FixedForm
import CombUnipotent.MYD.TwistRows

/-!
# When the historical and corrected marking conventions agree

A change of marking preserves each signed diagram. Multiplicity freeness implies that
even one common marked point must be fixed. All terms have the same column heights,
so this single fixed point forces equality of the entire ordered lists.
-/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {γ : RootType} {E : ILS} {τ : PBP} {w : PPSet}

/-- A test on the BV columns, with zero padding. At length i+1 the difference
of adjacent columns is the number of rows whose two marks would change. -/
def NoRelabelRows (cs : DualPart) (γ : RootType) : Prop :=
  ∀ i : ℕ, ILS.relabelAt γ (i + 1) → cs.getD i 0 - cs.getD (i + 1) 0 = 0

theorem IsDiagram.change_iff (hd : IsDiagram dp γ E) :
    ILS.changePoint γ E.marked = E.marked ↔ NoRelabelRows (bvCols dp γ) γ := by
  have hc (i : ℕ) :
      (E.markedRows i).1.natAbs + (E.markedRows i).2.natAbs =
      (bvCols dp γ).getD i 0 - (bvCols dp γ).getD (i + 1) 0 := by
    have h := SYD.row_count E.unmark i
    rw [hd.shape i, hd.shape (i+1)] at h
    rw [← h, ← show E.signedRows i = SYD.value E.unmark i by rfl, ILS.signedRows_eq]
  rw [ILS.change_marked, ILS.marked_eq]
  simp only [ILS.markedRows_relabel, ILS.relabelRow]
  constructor
  · intro h i hi
    have he := h i
    rw [ite_eq_left hi, Prod.ext_iff] at he
    rw [← hc]
    dsimp at he
    omega
  · intro h i
    split
    · next hi =>
      have := (hc i).trans (h i hi)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rfl

/-- An overlap forces the row test even when a cycle has many summands. -/
theorem legacy_intersection (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ)
    {x : ILS.MarkedPoint} (ho : x ∈ (τ.oldCycle w).realize.support)
    (hn : x ∈ (τ.cycle w).realize.support) : NoRelabelRows (bvCols dp γ) γ := by
  have hf := τ.cycle_multiplicity w
  have hm : ILS.changePoint γ x ∈ (τ.cycle w).realize.support := by
    rw [Finsupp.mem_support_iff, PBP.old_cycle_integral,
      ((mem_extended ..).mp ht).2.1, ILS.change_coefficient]
    exact Finsupp.mem_support_iff.mp ho
  obtain ⟨r,hr,rfl⟩ := (ACResult.mem_realize hf.1 x).mp hn
  apply (cycle_diagram h ht hr).change_iff.mp
  apply ACResult.support_inj hf hm hn
  rw [ILS.change_marked, ILS.forget_marked, ILS.forget_marked, ILS.signedRows_relabel]

/-- With no affected rows, every output tuple is literally unchanged. -/
theorem legacy_list_eq (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ)
    (hz : NoRelabelRows (bvCols dp γ) γ) : τ.oldCycle w = τ.cycle w := by
  have hs : (τ.cycle w).relabel γ = τ.oldCycle w := by
    rw [PBP.cycle_from_old, ((mem_extended ..).mp ht).2.1, ACResult.relabel_involutive]
  rw [← hs, ACResult.relabel]
  refine Eq.trans (b := (τ.cycle w).map id) (List.map_congr_left ?_) (List.map_id _)
  rintro ⟨c,E⟩ hr
  have hm : ILS.changePoint γ E.marked = E.marked :=
    (cycle_diagram h ht hr).change_iff.mpr hz
  rw [ILS.change_marked] at hm
  have he := ILS.readRows_marked (X := E.relabel γ) (n := E.length) (by simp [ILS.relabel])
  rw [hm, ILS.readRows_marked rfl] at he
  exact congrArg (Prod.mk c) he.symm

theorem legacy_cycle_disjoint_iff (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    Disjoint (τ.oldCycle w).realize.support (τ.cycle w).realize.support ↔
      ¬ NoRelabelRows (bvCols dp γ) γ := by
  constructor
  · intro hd hz
    rw [legacy_list_eq h ht hz] at hd
    obtain ⟨hn,hf⟩ := cycle_nonzero h ht
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr ((ACResult.realize_ne_zero hf.1).mpr hn)
    exact Finset.disjoint_left.mp hd hx hx
  · exact fun hn ↦ Finset.disjoint_left.mpr fun _ ho hx ↦ hn (legacy_intersection h ht ho hx)

/-- Equality is tested in the free abelian group on marked diagrams. -/
theorem legacy_cycle_eq_iff (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    (τ.oldCycle w).realize = (τ.cycle w).realize ↔ NoRelabelRows (bvCols dp γ) γ := by
  constructor
  · intro he
    obtain ⟨hn,hf⟩ := cycle_nonzero h ht
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr ((ACResult.realize_ne_zero hf.1).mpr hn)
    exact legacy_intersection h ht (by rw [he]; exact hx) hx
  · exact fun hz ↦ congrArg ACResult.realize (legacy_list_eq h ht hz)

theorem legacy_list_eq_iff (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    τ.oldCycle w = τ.cycle w ↔ NoRelabelRows (bvCols dp γ) γ :=
  ⟨fun he ↦ (legacy_cycle_eq_iff h ht).mp (congrArg ACResult.realize he), legacy_list_eq h ht⟩

/-- Each even boundary between two BV pairs detects a block of four dual rows.
The initial case uses the type B boundary lemma after prefixing a copy of the first row. -/
theorem bv_even_boundary_iff (h : OrbitInput dp .M) (j : ℕ) :
    (bvPairs dp).getD (2*j+1) 0 - (bvPairs dp).getD (2*j+2) 0 = 0 ↔
      row dp (2*j+1) = row dp (2*j+4) := by
  induction j generalizing dp with
  | zero =>
    cases dp with
    | nil => simp [bvPairs, row, h.regular]
    | cons x xs =>
      have hm {y : ℕ} (hy : y ∈ x :: x :: xs) : y ∈ x :: xs := by simpa using hy
      have hp : OrbitInput (x :: x :: xs) (bdLabel true) := by
        refine ⟨?_, fun y hy ↦ h.positive y (hm hy),
          fun y hy ↦ h.parity y (hm hy), by simp [bdLabel], by simp [bdLabel]⟩
        apply List.Pairwise.sortedGE
        refine List.pairwise_cons.mpr ⟨?_, h.sorted.pairwise⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact (List.pairwise_cons.mp h.sorted.pairwise).1 y hy
      simpa only [bdLabel, ↓reduceIte, bvCols, List.tail_cons, Nat.mul_zero, Nat.zero_add,
        row, hp.regular, h.regular, List.getD_cons_succ] using bv_third_row_iff hp 0
  | succ j ih =>
    simp only [row, h.regular, Nat.mul_succ, Nat.add_assoc]
    match dp with
    | [] => simp [bvPairs]
    | [x] => simp only [bvPairs]; split_ifs <;> simp
    | x :: y :: xs =>
      have ht : OrbitInput xs .M := h.tail.tail
      have he := ih ht
      simp only [row, ht.regular, Nat.add_sub_cancel, show 2*j+4-1 = 2*j+3 by omega] at he
      rw [bvPairs, show 2*j+(2+1)-1 = 2*j+2 by omega,
        show 2*j+(2+4)-1 = 2*j+5 by omega]
      split <;> simpa only [List.getD_cons_succ] using he

private theorem m_indices (cs : DualPart) :
    NoRelabelRows cs .M ↔ ∀ j : ℕ,
      cs.getD (8*j+1) 0 - cs.getD (8*j+2) 0 = 0 ∧
      cs.getD (8*j+3) 0 - cs.getD (8*j+4) 0 = 0 := by
  simp only [NoRelabelRows, ILS.relabelAt, decide_eq_true_eq]
  constructor
  · exact fun h j ↦ ⟨h (8*j+1) (by omega),h (8*j+3) (by omega)⟩
  · intro h i hi
    rcases (show i = 8*(i/8)+1 ∨ i = 8*(i/8)+3 by omega) with he | he
    · conv_lhs => rw [he]
      exact (h (i/8)).1
    · conv_lhs => rw [he]
      exact (h (i/8)).2

/-- In type M, test the first six dual rows out of every eight. -/
theorem noRelabelRows_M_iff (h : OrbitInput dp .M) :
    NoRelabelRows (bvCols dp .M) .M ↔ ∀ j : ℕ, row dp (8*j+1) = row dp (8*j+6) := by
  rw [m_indices, bvCols]
  refine forall_congr' fun j ↦ ?_
  have ha := bv_even_boundary_iff h (4*j)
  have hb := bv_even_boundary_iff h (4*j+1)
  rw [show 2*(4*j) = 8*j by omega] at ha
  rw [show 2*(4*j+1) = 8*j+2 by omega] at hb
  rw [ha, hb]
  change (row dp (8*j+1) = row dp (8*j+4) ∧ row dp (8*j+3) = row dp (8*j+6)) ↔ _
  clear ha hb
  have h1 := row_le dp (show 8*j+1 ≤ 8*j+3 by omega)
  have h2 := row_le dp (show 8*j+3 ≤ 8*j+4 by omega)
  have h3 := row_le dp (show 8*j+4 ≤ 8*j+6 by omega)
  omega

private theorem b_indices (a : ℕ) (cs : DualPart) :
    NoRelabelRows (a :: cs) .Bplus ↔ NoRelabelRows cs .M := by
  simp only [NoRelabelRows, ILS.relabelAt, decide_eq_true_eq]
  constructor
  · intro h i hi
    exact h (i+1) (by omega)
  · rintro h (_|i) hi
    · omega
    · exact h i (by omega)

/-- For either B tag, omit the first dual row before applying the type M test. -/
theorem noRelabelRows_B_iff (h : OrbitInput dp γ) (hb : PBP.IsB γ) :
    NoRelabelRows (bvCols dp γ) γ ↔ ∀ j : ℕ, row dp (8*j+2) = row dp (8*j+7) := by
  have ht : OrbitInput dp.tail .M := by
    rcases hb with rfl|rfl <;> cases dp <;> exact h.descent
  have he : NoRelabelRows (bvCols dp γ) γ ↔ NoRelabelRows (bvCols dp.tail .M) .M := by
    rcases hb with rfl|rfl <;> exact b_indices _ _
  rw [he, noRelabelRows_M_iff ht]
  refine forall_congr' fun j ↦ ?_
  have hs (i : ℕ) (hi : 0 < i) : row dp.tail i = row dp (i+1) := by
    simpa only [h.regular] using row_tail dp hi
  rw [hs _ (by omega), hs _ (by omega)]

theorem noRelabelRows_CD (cs : DualPart) (hc : γ = .C ∨ γ = .D) : NoRelabelRows cs γ := by
  rcases hc with rfl|rfl <;> simp [NoRelabelRows, ILS.relabelAt]

end DualPart

namespace BMSZ.Construction.LegacyILS
open DualPart BMSZ.Orbit
variable {dp : DualPart} {γ : RootType} {τ : PBP} {wp : Option PPSet} {c : Cache}

/-- Comparison at the cache entry point, including the absent selection. -/
theorem compute_comparison (h : OrbitInput dp γ) (ht : (τ,wp.getD ∅) ∈ extended dp γ)
    (hc : Sound c) :
    ∃ L d, compute τ wp c = some (L,d) ∧ Sound d ∧ Extends c d ∧
      (L = τ.cycle (wp.getD ∅) ↔ NoRelabelRows (bvCols dp γ) γ) ∧
      (L.realize = (τ.cycle (wp.getD ∅)).realize ↔ NoRelabelRows (bvCols dp γ) γ) ∧
      (Disjoint L.realize.support (τ.cycle (wp.getD ∅)).realize.support ↔
        ¬ NoRelabelRows (bvCols dp γ) γ) := by
  obtain ⟨d,he,hs,hx,_⟩ := run_eq ht hc
  exact ⟨_,d,he,hs,hx,legacy_list_eq_iff h ht,legacy_cycle_eq_iff h ht,
    legacy_cycle_disjoint_iff h ht⟩

end BMSZ.Construction.LegacyILS
