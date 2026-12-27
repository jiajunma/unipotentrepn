import CombUnipotent.MYD.QuasiCriterionTies
import CombUnipotent.MYD.QuasiCriterionCuts
import CombUnipotent.MYD.OrthogonalBase

/-! # The sharp cycle size bound in types B and D -/

namespace DualPart.PairSupport
open BMSZ.Orbit SignatureCounts ACResult
variable {dp : DualPart} {x y : ℕ} {b : Bool} {τ ρ : PBP} {w : PPSet}

private theorem small (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w)
    (hl : dp.length ≤ 1) : (τ.cycle w).length = 1 := by
  have hq : Quasi dp (bdLabel b) := by
    rw [quasi_iff_tieLengths_empty h]
    have ht : dp.tail = [] := List.length_eq_zero_iff.mp (by simp; omega)
    cases b <;> simp [tieLengths,bdLabel,ht,ties]
  obtain ⟨_,he,_⟩ := t.singleton h hq
  rw [he]; rfl

private theorem one_cuts (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w)
    (hne : dp ≠ []) (hd : tailClass τ = .DD) (hl : (τ.cycle w).length = 1) :
    (τ.cycle w).cutCount = 2 * (τ.cycle w).length := by
  have hh := t.input h (.inr hne)
  have hε := hh.tail.tailClass_d.mp hd
  have hp : (τ.cycle w).truncPlus ≠ [] := by
    rw [Ne,hh.plus_zero,(PBP.epsilon_zero_iff_paperTailSymbol_d hh.tail).mp hε]
    decide
  have ha := List.length_pos_iff.mpr hp
  have hb := List.length_pos_iff.mpr (hh.minus_ne.mpr hε)
  have hc := cutCount_le (τ.cycle w)
  rw [cutCount] at hc ⊢
  omega

private theorem strict_step (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (t : BDParam (x :: y :: dp) b τ w) (hn : y ≠ first dp) :
    (τ.cycle w).length = (τ.descended.descended.cycle w.descendCM).length ∧
    (tailClass τ = .DD → (τ.cycle w).cutCount = 2 * (τ.cycle w).length) := by
  have u := τ.isDescent_descended
  have v := τ.descended.isDescent_descended
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have ht := bd_tail h t.paint
  by_cases hz : τ.descended.depth = 0
  · have hz' := (depth_iff hi hu).mp hz
    rw [bd_mid_type t h u] at hz'
    obtain ⟨rfl,rfl,rfl⟩ := bd_mid_zero h hz'
    have h₁ : (τ.cycle w).length = 1 := by
      have ha := PBP.last_signed ht hz w 0
      rw [pre_zero] at ha
      rw [ha]; rfl
    exact ⟨h₁.trans (small (bd_rest h) (t.double h u v) (by simp)).symm,
      fun hd ↦ one_cuts h t (by simp) hd h₁⟩
  have hh := lemma_11_5_a hi hu ht u v (bd_nonzero h t) hz hn
  rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic (ht.middle u).1] at hh
  rw [hh]
  refine ⟨PBP.standardCycle_length ..,fun hd ↦ ?_⟩
  have hε := ht.tailClass_d.mp hd
  obtain ⟨ha,hb,_⟩ := PBP.paperTail_bounds ht ((PBP.epsilon_zero_iff_paperTailSymbol_d ht).mp hε)
  rw [PBP.standardCycle,hε,cutCount_family_pos _ ha hb]

/-- At a strict step the size is preserved. At a tie it is at most the
sum of the sizes of the two inner truncations. A balanced d tail realizes
both this bound and the bound for the next truncation simultaneously. -/
theorem bd_step (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (t : BDParam (x :: y :: dp) b τ w) :
    let L := τ.descended.descended.cycle w.descendCM
    let m := if y = first dp then L.cutCount else L.length
    let n := factor (x :: y :: dp) * (τ.cycle w).length
    (τ.cycle w).length ≤ m ∧ (τ.cycle w).cutCount ≤ n ∧
      (tailClass τ = .DD → τ.paperTailSignature.1 = τ.paperTailSignature.2 →
        (τ.cycle w).length = m ∧ (τ.cycle w).cutCount = n) := by
  dsimp only
  rw [factor_pair h]
  by_cases he : y = first dp
  · simp only [ite_eq_left he,and_iff_left he]
    cases dp with
    | nil => exact (h.tail.head_pos.ne' he).elim
    | cons z dp =>
      rw [first_cons] at he
      subst z
      have hp := (t.split h τ.isDescent_descended τ.descended.isDescent_descended).1
      rw [cutCount_perm hp,hp.length_eq]
      have hs := τ.paperTailSignature_sum
      rw [(bd_step_numbers h t.paint τ.isDescent_descended
        τ.descended.isDescent_descended).1] at hs
      refine ⟨τ.split_length_le _,?_,fun hd ha ↦ ?_⟩
      · split
        · rw [one_mul]
          exact τ.split_cutCount_le _ (by omega)
        · exact cutCount_le _
      · have ht := bd_tail h t.paint
        have hε := ht.tailClass_d.mp hd
        obtain ⟨hp,hq,_⟩ := PBP.paperTail_bounds ht
          ((PBP.epsilon_zero_iff_paperTailSymbol_d ht).mp hε)
        refine ⟨τ.split_length _ hp hq,?_⟩
        rw [τ.split_cutCount _ hε ha hq]
        have hle := h.head_ge
        have hmod := h.head_mod.trans (h.row_mod y (by simp)).symm
        split_ifs <;> omega
  · obtain ⟨hl,hc⟩ := strict_step h t he
    rw [ite_eq_right he,ite_eq_right (fun hh ↦ he hh.2)]
    exact ⟨hl.le,cutCount_le _,fun hd _ ↦ ⟨hl,hc hd⟩⟩

theorem bd_bound {dp : DualPart} {τ : PBP} {w : PPSet} (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w) :
    (τ.cycle w).length ≤ power dp.tail ∧
      (τ.cycle w).cutCount ≤ factor dp * power dp.tail := by
  match dp with
  | [] | [_] =>
    have hl := small h t (by simp)
    have hc := cutCount_le (τ.cycle w)
    simp [power,factor,ties,hl] at hc ⊢
    exact hc
  | x :: y :: dp =>
    obtain ⟨hl,hc,_⟩ := bd_step h t
    obtain ⟨ha,hb⟩ := bd_bound (bd_rest h) (t.double h τ.isDescent_descended
      τ.descended.isDescent_descended)
    have hh : (τ.cycle w).length ≤ power (y :: dp) := by
      rw [power_step h.tail]
      by_cases he : y = first dp
      · rw [ite_eq_left he] at hl ⊢
        exact hl.trans hb
      · rw [ite_eq_right he] at hl ⊢
        exact hl.trans ha
    exact ⟨hh,hc.trans (Nat.mul_le_mul_left _ hh)⟩
termination_by dp.length

private theorem small_peak (h : OrbitInput dp (bdLabel b)) (hl : dp.length ≤ 1) :
    ∃ τ ∈ bdList dp b ∅, dp ≠ [] → tailClass τ = .DD := by
  cases b with
  | false =>
    have he := h.length_D rfl
    obtain rfl : dp = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨emptyD,emptyD_mem,fun hn ↦ (hn rfl).elim⟩
  | true =>
    cases dp with
    | nil =>
      have hm : (1,0) ∈ (recurse true []).get .RC := by
        change (1,0) ∈ (singleB 0).get .RC
        simp [mem_singleB,Range]
      obtain ⟨τ,ht,_⟩ := List.mem_map.mp ((bd_one_B h hl .RC).mem_iff.mpr hm)
      exact ⟨τ,(mem_part.mp ht).1,fun hn ↦ (hn rfl).elim⟩
    | cons x dp =>
      obtain rfl : dp = [] := by simpa using hl
      have hx : x % 2 = 0 := h.head_mod
      have hm : (x,1) ∈ (recurse true [x]).get .DD := by
        change (x,1) ∈ (singleB (x/2)).get .DD
        simp [mem_singleB,Range,h.head_pos]; omega
      obtain ⟨τ,ht,_⟩ := List.mem_map.mp ((bd_one_B h hl .DD).mem_iff.mpr hm)
      exact ⟨τ,(mem_part.mp ht).1,fun _ ↦ (mem_part.mp ht).2⟩

/-- One painting works for all primitive selections. When the partition
is nonempty it also gives the sharp bound for the next pair of cuts. -/
theorem bd_peak {dp : DualPart} (h : OrbitInput dp (bdLabel b)) :
    ∃ τ ∈ bdList dp b ∅, (dp ≠ [] → tailClass τ = .DD) ∧
      ∀ w ∈ selections dp (bdLabel b), (τ.cycle w).length = power dp.tail ∧
        (dp ≠ [] → (τ.cycle w).cutCount = factor dp * power dp.tail) := by
  match dp with
  | [] | [_] =>
    obtain ⟨τ,ht,hd⟩ := small_peak h (by simp)
    refine ⟨τ,ht,hd,fun w hw ↦ ?_⟩
    have hl := small h ⟨ht,hw⟩ (by simp)
    refine ⟨by simp [hl,power,ties],fun hn ↦ ?_⟩
    rw [one_cuts h ⟨ht,hw⟩ hn (hd hn) hl]
    simp [factor,power,ties,hl]
  | x :: y :: dp =>
    obtain ⟨ρ,hr,hd,ih⟩ := bd_peak (bd_rest h)
    let m := (x-y)/2+1
    have hh : y = first dp → dp ≠ [] := by
      rintro he rfl
      exact h.tail.head_pos.ne' he
    have hm : (m,m) ∈ (tailD m).get .DD := by
      rw [mem_tailD]
      exact ⟨by omega,show 0 < m ∧ 0 < m from ⟨Nat.succ_pos _,Nat.succ_pos _⟩⟩
    obtain ⟨τ,⟨ht,hc,he,hs⟩,_⟩ := (prop_11_4_coordinates (ρ := ρ) h).mpr
      ⟨hm,hr,fun hy ↦ .inl (hd (hh hy))⟩
    refine ⟨τ,ht,fun _ ↦ hc,fun w hw ↦ ?_⟩
    have t : BDParam (x :: y :: dp) b τ w := ⟨ht,hw⟩
    have hu := (t.double h τ.isDescent_descended τ.descended.isDescent_descended).choice
    obtain ⟨hl,hk⟩ := (bd_step h t).2.2 hc (by rw [← τ.tailExp_cast,he])
    obtain ⟨ha,hb⟩ := ih w.descendCM hu
    rw [hs] at hl
    rw [List.tail_cons,power_step h.tail]
    have heq : (τ.cycle w).length =
        if y = first dp then factor dp * power dp.tail else power dp.tail := by
      rw [hl]
      split
      · exact hb (hh (by assumption))
      · exact ha
    exact ⟨heq,fun _ ↦ hk.trans (congrArg (factor (x :: y :: dp) * ·) heq)⟩
termination_by dp.length

end DualPart.PairSupport
