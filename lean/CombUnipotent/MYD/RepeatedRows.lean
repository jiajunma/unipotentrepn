import CombUnipotent.MYD.OrthogonalBase
import CombUnipotent.MYD.TailRecovery

/-! # Repeated rows and the two alternatives in Construction, Lemma 11.10

The last BV column supplies the mark (y,1). Two inverse double descents
then produce the same surviving mark with different outer tail signatures.
All primitive selections in the construction are empty.
-/

namespace DualPart.RepeatedRows
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y : ℕ} {b : Bool} {τ ρ : PBP}

/-- In B the last step starts from a single even row. In D it ends in a unit row. -/
def baseRows (b : Bool) (y : ℕ) : DualPart := y :: (if b then [] else [1])

/-- Rows two through five have the same positive length. -/
def rows (b : Bool) (x y : ℕ) : DualPart := x :: y :: y :: y :: baseRows b y

theorem input (b : Bool) (m n : ℕ) :
    let r := 2*n + 1 + b.toNat
    OrbitInput (rows b (r+2*m) r) (bdLabel b) := by
  cases b <;> dsimp only <;>
    refine ⟨List.Pairwise.sortedGE ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rows, baseRows, bdLabel, GoodParity, oddRows] <;> omega

theorem no_gap (h : OrbitInput (rows b x y) (bdLabel b)) : ¬TailGap (rows b x y) := by
  have hp : 0 < y := h.tail.head_pos
  unfold TailGap
  simp only [row, h.regular]
  cases b <;> exact fun hh ↦ (lt_irrefl y) (hh rfl hp)

private theorem base_mark (h : OrbitInput (baseRows b y) (bdLabel b)) (hy : 0 < y) :
    ∃ ρ : PBP, ρ ∈ bdList (baseRows b y) b ∅ ∧ tailClass ρ = .DD ∧
      ρ.cycle ∅ = [(1, [(↑y, 1)])] := by
  have hw : (bvDiagram h).rowLen 0 = 1 := by
    rw [bv_first_row]; cases b <;> rfl
  have hm : ((↑y, 1) : ℤ × ℤ) ∈ SignTargetSet (bvDiagram h).card := by
    rw [mem_SignTargetSet, bvDiagram_card]
    cases b <;> simp [bdLabel, baseRows, orbitDim]
  obtain ⟨⟨⟨⟨ρ, w⟩, t⟩, e⟩, he⟩ := (lemma_11_1_b h hw).2 ⟨_, hm⟩
  change BDParam (baseRows b y) b ρ w at t
  obtain ⟨ht, _, rfl⟩ := t.column_base h hw
  have hz := congrArg Subtype.val he
  simp only [signedFirstBD, bdFirstMark_eq h hw] at hz
  have hs : e = 0 ∧ ρ.epsilon = 0 := by
    simp only [bdEntry, lemma_11_1_signed_first_entry] at hz
    split_ifs at hz <;> simp only [Prod.mk.injEq] at hz <;> omega
  refine ⟨ρ, t.paint, ht.tailClass_d.mpr hs.2, ?_⟩
  have hc := t.column_cycle h hw e
  rw [hz, hs.1, ACResult.pre_zero] at hc
  exact hc

private theorem lift_pair (h : OrbitInput (x :: y :: y :: dp) (bdLabel b))
    (hr : ρ ∈ bdList (y :: dp) b ∅) (c : TailClass) (u : Exponent)
    (hu : u ∈ (tailD ((x-y)/2+1)).get c)
    (hi : tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC c u)) :
    ∃ τ : PBP, BDParam (x :: y :: y :: dp) b τ ∅ ∧ tailClass τ = c ∧
      τ.paperTailSignature = (↑u.1, ↑u.2) ∧ τ.epsilon = (if c = .DD then 0 else 1) ∧
      (τ.cycle ∅).Perm (τ.plusCycle (ρ.cycle ∅) ++ τ.minusCycle (ρ.cycle ∅)) := by
  obtain ⟨τ, ⟨ht, hc, he, hd⟩, _⟩ :=
    (prop_11_4_coordinates (ρ := ρ) h).mpr ⟨hu, hr, fun _ ↦ hi⟩
  have t : BDParam (x :: y :: y :: dp) b τ ∅ :=
    ⟨ht, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hε := (bd_tail h ht).tailClass_d
  rw [hc] at hε
  refine ⟨τ, t, hc, by rw [← τ.tailExp_cast, he], ?_, ?_⟩
  · split
    · exact hε.mp (by assumption)
    · have : τ.epsilon ≠ 0 := mt hε.mpr (by assumption)
      omega
  · have hs := (t.split h τ.isDescent_descended τ.descended.isDescent_descended).1
    rw [hd, show PPSet.descendCM ∅ = ∅ by ext; simp [PPSet.mem_descendCM]] at hs
    exact hs

private def pivot (y : ℕ) : ACResult := [(1, [(0, 0), (0, 0), (↑y, 0)])]

private theorem inner_d (h : OrbitInput (y :: y :: baseRows b y) (bdLabel b))
    (hr : ρ ∈ bdList (baseRows b y) b ∅) (hd : tailClass ρ = .DD)
    (hc : ρ.cycle ∅ = [(1, [(↑y, 1)])]) :
    ∃ τ : PBP, τ ∈ bdList (y :: y :: baseRows b y) b ∅ ∧ tailClass τ = .DD ∧
      (τ.cycle ∅).truncMinus = pivot y := by
  obtain ⟨τ, t, ht, he, hε, hp⟩ := lift_pair h hr .DD (1, 1)
    (by simp [mem_tailD, Range]) (.inl hd)
  refine ⟨τ, t.paint, ht, ?_⟩
  have hs : (τ.cycle ∅).truncMinus.Perm
      (τ.plusCycle (ρ.cycle ∅) ++ τ.minusCycle (ρ.cycle ∅)).truncMinus := hp.filterMap _
  have hh : 1 ≤ (y : ℤ) := by have := h.head_pos; omega
  have hγ : τ.paperGammaTau = 0 := by rw [PBP.paperGammaTau, he]; rfl
  have hu : (τ.plusCycle (ρ.cycle ∅) ++ τ.minusCycle (ρ.cycle ∅)).truncMinus = pivot y := by
    simp [PBP.plusCycle, PBP.minusCycle, ACResult.family, ACResult.intermediate, he, hε,
      ACResult.augment, ILS.augment, hγ, hc, ACResult.truncPlus, ACResult.truncMinus,
      ILS.charTwistCM, List.mapIdx_cons, ILS.charTwistCMRow, hh, pivot]
  rw [hu] at hs
  exact List.perm_singleton.mp hs

private theorem inner_r (h : OrbitInput (y :: y :: baseRows b y) (bdLabel b))
    (hr : ρ ∈ bdList (baseRows b y) b ∅) (hd : tailClass ρ = .DD)
    (hc : ρ.cycle ∅ = [(1, [(↑y, 1)])]) :
    ∃ τ : PBP, τ ∈ bdList (y :: y :: baseRows b y) b ∅ ∧ tailClass τ = .RC ∧
      (τ.cycle ∅).truncPlus = pivot y ∧ (τ.cycle ∅).truncMinus = [] := by
  obtain ⟨τ, t, ht, he, hε, hp⟩ := lift_pair h hr .RC (2, 0)
    (by simp [mem_tailD, Range]) (.inl hd)
  refine ⟨τ, t.paint, ht, ?_⟩
  have hγ : τ.paperGammaTau = 1 := by rw [PBP.paperGammaTau, he]; rfl
  have hu : τ.plusCycle (ρ.cycle ∅) ++ τ.minusCycle (ρ.cycle ∅) =
      [(1, [(1, 0), (0, 0), (↑y, 0)])] := by
    simp [PBP.plusCycle, PBP.minusCycle, ACResult.family, ACResult.intermediate, he, hε,
      ACResult.augment, ILS.augment, hγ, hc, ACResult.truncMinus, ILS.charTwistCM,
      List.mapIdx_cons, ILS.charTwistCMRow, ACResult.twistBD, ILS.twistBD, ILS.twistBDRow]
  rw [hu, List.perm_singleton] at hp
  rw [hp]
  exact ⟨rfl, rfl⟩

/-- The common marked diagram, with arbitrary first and last multiplicities. -/
def common (p : ℤ) (y : ℕ) : ACResult :=
  [(1, [(p, 0), (0, 0), (0, 0), (0, 0), (↑y, 0)])]

private theorem pivot_shift (y : ℕ) (τ : PBP) :
    (pivot y).intermediate τ 0 = [(1, [(0, 0), (0, 0), (0, 0), (↑y, 0)])] := by
  simp [pivot, ACResult.intermediate, ILS.charTwistCM, ILS.augment,
    List.mapIdx_cons, ILS.charTwistCMRow]

private theorem outer_positive {m : ℕ} (h : OrbitInput (rows b (y+2*m) y) (bdLabel b)) :
    ∃ τ σ : PBP, BDParam (rows b (y+2*m) y) b τ ∅ ∧ BDParam (rows b (y+2*m) y) b σ ∅ ∧
      τ.paperTailSignature = (2*(m : ℤ)+2, 0) ∧ σ.paperTailSignature = (2*(m : ℤ)+1, 1) ∧
      τ.epsilon = 1 ∧ σ.epsilon = 1 ∧
      τ.cycle ∅ = common (2*m+1) y ∧ σ.cycle ∅ = common (2*m+1) y := by
  have hi := bd_rest h
  obtain ⟨ρ, hr, hd, hc⟩ := base_mark (bd_rest hi) hi.head_pos
  obtain ⟨a, ha, hda, hma⟩ := inner_d hi hr hd hc
  obtain ⟨b', hb, hrb, hpb, hmb⟩ := inner_r hi hr hd hc
  obtain ⟨τ, t, _, ht, hε, hl⟩ := lift_pair h ha .RC (2*m+2, 0)
    (by rw [mem_tailD]; simp only [Range]; omega) (.inl hda)
  obtain ⟨σ, s, _, hs, hδ, hk⟩ := lift_pair h hb .RC (2*m+1, 1)
    (by rw [mem_tailD]; simp only [Range]; omega) (.inr ⟨hrb, by simp [HasSC]⟩)
  norm_num at ht hs hε hδ
  have hm : (0 : ℤ) ≤ 2*m+1 := by omega
  have hn : (2 : ℤ)*m+2-1 = 2*m+1 := by omega
  have hu (ν : PBP) : ACResult.intermediate [] ν 0 = [] := rfl
  refine ⟨τ, σ, t, s, ht, hs, hε, hδ, ?_, ?_⟩
  · have he : τ.plusCycle (a.cycle ∅) ++ τ.minusCycle (a.cycle ∅) = common (2*m+1) y := by
      simp [PBP.plusCycle, PBP.minusCycle, ht, hε, hma, pivot_shift, ACResult.family,
        ACResult.augment, ACResult.twistBD, ILS.augment, ILS.twistBD, List.mapIdx_cons,
        ILS.twistBDRow, common, hn, hm]
    rw [he] at hl
    exact List.perm_singleton.mp hl
  · have he : σ.plusCycle (b'.cycle ∅) ++ σ.minusCycle (b'.cycle ∅) = common (2*m+1) y := by
      simp [PBP.plusCycle, PBP.minusCycle, hs, hδ, hpb, hmb, pivot_shift, ACResult.family,
        ACResult.augment, ACResult.twistBD, ILS.augment, ILS.twistBD, List.mapIdx_cons,
        ILS.twistBDRow, common, hm, hu]
    rw [he] at hk
    exact List.perm_singleton.mp hk

private theorem common_ne (p : ℤ) (y : ℕ) : (common p y).realize ≠ 0 := by
  have hu : (common p y).UnitCoeffs := by
    intro r hr
    rw [common, List.mem_singleton] at hr
    rw [hr]
  exact (ACResult.realize_ne_zero hu).mpr (List.cons_ne_nil _ _)

/-- The positive-truncation alternative of Lemma 11.10 fails even for equal
whole cycles, equal signatures and nonzero positive truncations. -/
theorem positive {m : ℕ} (h : OrbitInput (rows b (y+2*m) y) (bdLabel b)) :
    ∃ τ σ : PBP, BDParam (rows b (y+2*m) y) b τ ∅ ∧ BDParam (rows b (y+2*m) y) b σ ∅ ∧
      τ.signature = σ.signature ∧ τ.epsilon = 1 ∧ σ.epsilon = 1 ∧
      τ.paperTailSignature = (2*(m : ℤ)+2, 0) ∧ σ.paperTailSignature = (2*(m : ℤ)+1, 1) ∧
      τ.paperTailSignature ≠ σ.paperTailSignature ∧
      τ.cycle ∅ = common (2*m+1) y ∧ σ.cycle ∅ = common (2*m+1) y ∧
      (τ.cycle ∅).truncPlus.realize = (σ.cycle ∅).truncPlus.realize ∧
      (τ.cycle ∅).truncPlus.realize ≠ 0 := by
  obtain ⟨τ, σ, t, s, ht, hs, he, hf, hu, hv⟩ := outer_positive h
  have hp := cycle_signature (h.of_ordinary t.type.symm) t.mem
    (σ := σ) (v := ∅) (by rw [hu, hv])
  refine ⟨τ, σ, t, s, hp, he, hf, ht, hs, by simp [ht, hs], hu, hv,
    by rw [hu, hv], ?_⟩
  have hc : (τ.cycle ∅).truncPlus = common (2*m) y := by
    have hl : (1 : ℤ) ≤ 2*m+1 := by omega
    simp [hu, common, ACResult.truncPlus, hl]
  rw [hc]
  exact common_ne _ _

private theorem outer_negative {m : ℕ} (hm : 0 < m)
    (h : OrbitInput (rows b (y+2*m) y) (bdLabel b)) :
    ∃ τ σ : PBP, BDParam (rows b (y+2*m) y) b τ ∅ ∧ BDParam (rows b (y+2*m) y) b σ ∅ ∧
      τ.paperTailSignature = (2*(m : ℤ)+1, 1) ∧ σ.paperTailSignature = (2*(m : ℤ), 2) ∧
      τ.epsilon = 0 ∧ σ.epsilon = 0 ∧
      (τ.cycle ∅).truncMinus = common (2*m) y ∧ (σ.cycle ∅).truncMinus = common (2*m) y := by
  have hi := bd_rest h
  obtain ⟨ρ, hr, hd, hc⟩ := base_mark (bd_rest hi) hi.head_pos
  obtain ⟨a, ha, hda, hma⟩ := inner_d hi hr hd hc
  obtain ⟨b', hb, hrb, hpb, hmb⟩ := inner_r hi hr hd hc
  obtain ⟨τ, t, _, ht, hε, hl⟩ := lift_pair h ha .DD (2*m+1, 1)
    (by rw [mem_tailD]; simp only [Range]; omega) (.inl hda)
  obtain ⟨σ, s, _, hs, hδ, hk⟩ := lift_pair h hb .DD (2*m, 2)
    (by rw [mem_tailD]; simp only [Range]; omega) (.inr ⟨hrb, by simp [HasSC]⟩)
  norm_num at ht hs hε hδ
  have h0 : (0 : ℤ) ≤ 2*m := by omega
  have hu (ν : PBP) : ACResult.intermediate [] ν 0 = [] := rfl
  refine ⟨τ, σ, t, s, ht, hs, hε, hδ, ?_, ?_⟩
  · have hp : (τ.plusCycle (a.cycle ∅)).truncMinus = [] := by
      apply Classical.byContradiction
      intro hn
      change (τ.plusCycle (a.cycle ∅)).truncMinus ≠ [] at hn
      rw [PBP.plusCycle, ACResult.family_minus, ht] at hn
      simp at hn
    have hn : (τ.minusCycle (a.cycle ∅)).truncMinus = common (2*m) y := by
      rw [PBP.minusCycle, hma, pivot_shift]
      simp [ht, hε, ACResult.family, ACResult.augment,
        ILS.augment, ACResult.truncMinus, common, h0]
    have he : (τ.cycle ∅).truncMinus.Perm
        (τ.plusCycle (a.cycle ∅) ++ τ.minusCycle (a.cycle ∅)).truncMinus := hl.filterMap _
    unfold ACResult.truncMinus at he hp hn
    rw [List.filterMap_append, hp, List.nil_append, hn] at he
    exact List.perm_singleton.mp he
  · have he : σ.plusCycle (b'.cycle ∅) ++ σ.minusCycle (b'.cycle ∅) =
        [(1, [(2*(m : ℤ), 1), (0, 0), (0, 0), (0, 0), (↑y, 0)])] := by
      simp [PBP.plusCycle, PBP.minusCycle, hs, hδ, hpb, hmb, pivot_shift, ACResult.family,
        ACResult.augment, ILS.augment, h0, hu]
    rw [he, List.perm_singleton] at hk
    rw [hk]
    rfl

/-- Equation (11.18) fails to determine the tail even when the signatures
coincide. Both negative truncations are a single term of coefficient one. -/
theorem negative {m : ℕ} (hm : 0 < m)
    (h : OrbitInput (rows b (y+2*m) y) (bdLabel b)) :
    ∃ τ σ : PBP, BDParam (rows b (y+2*m) y) b τ ∅ ∧ BDParam (rows b (y+2*m) y) b σ ∅ ∧
      τ.signature = σ.signature ∧ τ.epsilon = 0 ∧ σ.epsilon = 0 ∧
      τ.paperTailSignature = (2*(m : ℤ)+1, 1) ∧ σ.paperTailSignature = (2*(m : ℤ), 2) ∧
      τ.paperTailSignature ≠ σ.paperTailSignature ∧
      (τ.cycle ∅).truncMinus = common (2*m) y ∧ (σ.cycle ∅).truncMinus = common (2*m) y ∧
      (τ.cycle ∅).truncMinus.realize = (σ.cycle ∅).truncMinus.realize ∧
      (τ.cycle ∅).truncMinus.realize ≠ 0 := by
  obtain ⟨τ, σ, t, s, ht, hs, he, hf, hu, hv⟩ := outer_negative hm h
  refine ⟨τ, σ, t, s, ?_, he, hf, ht, hs, by simp [ht, hs], hu, hv,
    by rw [hu, hv], by rw [hu]; exact common_ne _ _⟩
  have hc : ((τ.cycle ∅).cut false).Perm ((σ.cycle ∅).cut false) := by
    change (τ.cycle ∅).truncMinus.Perm (σ.cycle ∅).truncMinus
    rw [hu, hv]
  have hn : (τ.cycle ∅).cut false ≠ [] := by
    change (τ.cycle ∅).truncMinus ≠ []
    rw [hu]
    exact List.cons_ne_nil _ _
  obtain ⟨r, hr, ha⟩ := ACResult.cut_ne.mp hn
  have hr' := ACResult.cut_mem_transfer hc hr ha
  have hh := (τ.cycle_valid_sign ∅ r hr).2.symm.trans (σ.cycle_valid_sign ∅ r hr').2
  simp only [Prod.mk.injEq, Int.natCast_inj] at hh
  exact Prod.ext hh.1 hh.2

end DualPart.RepeatedRows
