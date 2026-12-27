import CombUnipotent.MYD.OrthogonalBase
import CombUnipotent.MYD.TailBranches

/-! # First marks of the integral cycles in Construction, Lemmas 11.5–11.6

In the free abelian group we can apply both formulas even when a lift has
already reached a base case. Extra zero pairs at the end are immaterial.
-/

namespace ACResult
open BMSZ.Orbit.SYD
variable {L : ACResult} {a b : ℤ} {e : Fin 2} {x : ILS.MarkedPoint}

/-- A term in a realized family has the prescribed signed first pair. -/
theorem family_first (h : x ∈ (L.family a b e).realize.support) :
    0 ≤ a ∧ 0 ≤ b ∧ x.val 0 = (a, if e = 1 then -b else b) := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp h
  unfold realize
  have aux (A : ACResult) (ha : ∀ r ∈ A, r ∈ L.family a b e) : A.realize x = 0 := by
    induction A with
    | nil => rfl
    | cons z zs ih =>
      have hz := ha z List.mem_cons_self
      obtain ⟨h₁,h₂,_⟩ := mem_family.mp hz
      have hne : ILS.marked z.2 ≠ x := by
        rintro rfl
        exact hn ⟨h₁,h₂,mark_family hz⟩
      rw [show z :: zs = [z] ++ zs from rfl, realize_append, add_apply,
        ih (fun r hr ↦ ha _ (List.mem_cons_of_mem _ hr)), add_zero]
      simp [realize, hne]
  exact aux _ (fun _ hr ↦ hr)

private theorem pad_once (z : ℤ × ℤ) : ILS.marked [z,(0,0)] = ILS.marked [z] :=
  ILS.marked_pad [z]

private theorem pad_twice (z : ℤ × ℤ) : ILS.marked [z,(0,0),(0,0)] = ILS.marked [z] :=
  (ILS.marked_pad [z,(0,0)]).trans (pad_once z)

end ACResult

namespace PBP
open BMSZ.Orbit.SYD
variable {τ : PBP}

/-- The input of (11.11) and (11.13)–(11.14) after two descents. -/
def twiceCycle (τ : PBP) (w : PPSet) := τ.descended.descended.cycle w.descendCM

private theorem empty_M_next (hu : τ.depth = 0) (hm : τ.γ = .M) :
    τ.descended.γ = .Bplus := by
  rw [τ.isDescent_descended.label, nextType, dite_eq_left hm, descentType_M, ite_eq_right]
  rintro ⟨z,hz⟩
  have hh := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hz).1
  rw [(τ.depth_zero.mp hu).1] at hh
  exact YoungDiagram.notMem_bot _ hh

private theorem single_B (hb : IsB τ.γ) (ht : τ.HasTail) (hu : τ.descended.depth = 0)
    (hm : τ.descended.γ = .M) (w : PPSet) :
    (τ.cycle w).realize = (τ.plusCycle (τ.twiceCycle w)).realize ∧
      τ.minusCycle (τ.twiceCycle w) = [] := by
  have h := τ.isDescent_descended
  have k := τ.descended.isDescent_descended
  have hd := empty_M_next hu hm
  have he := k.empty hu
  obtain ⟨hp,_⟩ := empty_cols hu
  obtain ⟨_,_,hp',_⟩ := twoShapesB hb h k
  rw [hp'] at hp
  have hs := twoStep_signature_B hb h k (by omega)
  rw [empty_signature he, hd, hp] at hs
  simp [tag,Prod.ext_iff] at hs
  have heq : τ.paperTailSignature = (↑τ.signature.1, (↑τ.signature.2 : ℤ) + 1) := by
    rw [Prod.ext_iff]
    dsimp
    constructor <;> omega
  have hi : τ.twiceCycle w = [(1,[(1,0)])] := by
    rw [twiceCycle, τ.descended.descended.cycle_empty _ he, hd]
    rfl
  have ho := last_signed ht hu w 0
  rw [ACResult.pre_zero] at ho
  rw [hi, ho]
  constructor
  · by_cases hε : τ.epsilon = 1 <;>
      simp [plusCycle, ACResult.family, ACResult.intermediate, heq, hε,
        ACResult.truncPlus, ACResult.twistBD, ACResult.augment, ACResult.realize,
        ILS.augment, ILS.charTwistCM, List.mapIdx_cons, ILS.charTwistCMRow, ILS.twistBD,
        ILS.twistBDRow, lemma_11_1_signed_first_entry, ACResult.pad_twice]
  · simp [minusCycle, ACResult.intermediate, ACResult.truncMinus, ACResult.family,
      ACResult.twistBD, ACResult.augment]

private theorem single_D (hg : τ.γ = .D) (ht : τ.HasTail) (hu : τ.descended.depth = 0)
    (w : PPSet) :
    (τ.cycle w).realize = (τ.standardCycle (τ.twiceCycle w) w.epsilon 0).realize := by
  have h := τ.isDescent_descended
  have k := τ.descended.isDescent_descended
  have he := k.empty hu
  obtain ⟨_,hq⟩ := empty_cols hu
  obtain ⟨_,hd,_,hq',_⟩ := twoShapes hg h k
  rw [hq'] at hq
  have hs := twoStep_signature_D hg h k
  rw [empty_signature he, hd, hq] at hs
  simp [tag, Prod.ext_iff] at hs
  have hi : τ.twiceCycle w = [(1,[])] := by
    rw [twiceCycle, τ.descended.descended.cycle_empty _ he, hd]
    rfl
  have ho := last_signed ht hu w 0
  rw [ACResult.pre_zero] at ho
  rw [hi, ho]
  by_cases hε : τ.epsilon = 1 <;> by_cases hw : w.epsilon = 1 <;>
    simp [standardCycle, ACResult.family, ACResult.intermediate, ← hs.1, ← hs.2, hε,
      ACResult.pre, ILS.innerPreTwist, hw, ACResult.twistBD, ACResult.augment, ACResult.realize, ILS.augment,
      ILS.charTwistCM, List.mapIdx_cons, ILS.charTwistCMRow, ILS.twistBD, ILS.twistBDRow,
      lemma_11_1_signed_first_entry, ACResult.pad_once]

end PBP

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts ACResult
variable {dp : DualPart} {b : Bool} {τ : PBP} {w : PPSet} {z : ILS.MarkedPoint}

/-- Formula (11.11) in the integral group, including a last pair of the form (x,1). -/
theorem lemma_11_5_a_integral (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w)
    (hlt : row dp 3 < row dp 2) :
    (τ.cycle w).realize = (τ.standardCycle (τ.twiceCycle w) w.epsilon
      (standardParameter dp.tail (bdLabel b).dualDescent)).realize := by
  match dp with
  | [] | [_] => simp [row, h.regular] at hlt
  | x :: y :: rest =>
    have hne : y ≠ first rest := by
      rw [row, row, h.regular] at hlt
      cases rest with
      | nil => exact h.tail.head_pos.ne'
      | cons z zs => exact (show z < y from hlt).ne'
    have u := τ.isDescent_descended
    have v := τ.descended.isDescent_descended
    obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
    have ht := bd_tail h t.paint
    by_cases hz : τ.descended.depth = 0
    · rw [depth_iff hi hu, bd_mid_type t h u] at hz
      obtain ⟨rfl,rfl,rfl⟩ := bd_mid_zero h hz
      have hg : τ.γ = .D := ((bd_cases t.type).resolve_left (by simp)).2
      have hk : standardParameter ([x,1] : DualPart).tail (bdLabel false).dualDescent = 0 := by
        change standardParameter [1] .C = 0
        decide
      rw [hk]
      exact PBP.single_D hg ht (t.last_D h).1 w
    have he := lemma_11_5_a hi hu ht u v (bd_nonzero h t) hz hne
    rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic (ht.middle u).1,
      bd_mid_type t h u] at he
    exact congrArg realize he

/-- Formula (11.12) includes the zero tie in type B, where only the plus branch remains. -/
theorem lemma_11_5_b_integral (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (he : row dp 2 = row dp 3) :
    (τ.cycle w).realize =
      (τ.plusCycle (τ.twiceCycle w)).realize + (τ.minusCycle (τ.twiceCycle w)).realize := by
  by_cases hl : dp.length ≤ 1
  · have hb : b = true := by
      cases b with
      | true => rfl
      | false =>
        have := h.length_D rfl
        have := List.length_pos_iff.mpr (hn.resolve_left (by decide))
        omega
    subst b
    obtain ⟨hg,ht,hu,hm,_⟩ := b_one_data h hl t.paint
    obtain ⟨hp,hn⟩ := PBP.single_B hg ht hu hm w
    rw [hp,hn,realize_nil,add_zero]
  rw [row, row, h.regular] at he
  obtain ⟨x,y,zs,rfl⟩ : ∃ x y zs, dp = x :: y :: y :: zs := by
    match dp with
    | [] | [_] => simp at hl
    | [x,y] => exact (h.tail.head_pos.ne' he).elim
    | x :: y :: z :: zs => exact ⟨x,y,zs, by rw [show z = y from he.symm]⟩
  have hp := (t.split h τ.isDescent_descended τ.descended.isDescent_descended).1
  rw [← realize_append]
  exact realize_perm hp

/-- Lemma 11.6(a) with the nonzero coefficient test in the integral cycle. -/
theorem lemma_11_6_a (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w)
    (hlt : row dp 3 < row dp 2) (hz : (τ.cycle w).realize z ≠ 0) :
    z.val 0 = (τ.paperTailSignature.1,
      if τ.epsilon = 1 then -τ.paperTailSignature.2 else τ.paperTailSignature.2) := by
  rw [lemma_11_5_a_integral h t hlt, PBP.standardCycle] at hz
  exact (family_first (Finsupp.mem_support_iff.mpr hz)).2.2

/-- Lemma 11.6(b), including the lower bound forced by survival. -/
theorem lemma_11_6_b (hz : (τ.plusCycle (τ.twiceCycle w)).realize z ≠ 0) :
    1 ≤ τ.paperTailSignature.2 ∧ z.val 0 = (τ.paperTailSignature.1,
      if τ.epsilon = 1 then -(τ.paperTailSignature.2 - 1) else τ.paperTailSignature.2 - 1) := by
  rw [PBP.plusCycle] at hz
  obtain ⟨_,hq,hz'⟩ := family_first (Finsupp.mem_support_iff.mpr hz)
  exact ⟨by omega,hz'⟩

/-- Lemma 11.6(c), including the lower bound forced by survival. -/
theorem lemma_11_6_c (hz : (τ.minusCycle (τ.twiceCycle w)).realize z ≠ 0) :
    1 ≤ τ.paperTailSignature.1 ∧ z.val 0 = (τ.paperTailSignature.1 - 1,
      if τ.epsilon = 1 then -τ.paperTailSignature.2 else τ.paperTailSignature.2) := by
  rw [PBP.minusCycle] at hz
  obtain ⟨hp,_,hz'⟩ := family_first (Finsupp.mem_support_iff.mpr hz)
  exact ⟨by omega,hz'⟩

/-- No marked point belongs to both summands of (11.12). -/
theorem branch_disjoint (τ : PBP) (w : PPSet) :
    Disjoint (τ.plusCycle (τ.twiceCycle w)).realize.support
      (τ.minusCycle (τ.twiceCycle w)).realize.support := by
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  have hl := (lemma_11_6_b (Finsupp.mem_support_iff.mp h₁)).2
  have hr := (lemma_11_6_c (Finsupp.mem_support_iff.mp h₂)).2
  have := congrArg Prod.fst (hl.symm.trans hr)
  dsimp at this
  omega

/-- Proposition 11.7 on the two integral summands, including zero ties. -/
theorem prop_11_7_integral (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (he : row dp 2 = row dp 3) :
    let A := (τ.plusCycle (τ.twiceCycle w)).realize
    let B := (τ.minusCycle (τ.twiceCycle w)).realize
    (∀ z ∈ A.support, A z = 1) ∧ (∀ z ∈ B.support, B z = 1) := by
  have hh := (integral_cycle (h.of_ordinary t.type.symm) t.mem).2
  rw [lemma_11_5_b_integral h hn t he] at hh
  have hd := Finset.disjoint_left.mp (branch_disjoint τ w)
  constructor
  · intro z hz
    have he := not_not.mp (mt Finsupp.mem_support_iff.mpr (hd hz))
    simpa only [add_apply, he, add_zero] using
      hh z (by simpa only [Finsupp.mem_support_iff, add_apply, he, add_zero] using hz)
  · intro z hz
    have he := not_not.mp (mt Finsupp.mem_support_iff.mpr (fun ha ↦ hd ha hz))
    simpa only [add_apply, he, zero_add] using
      hh z (by simpa only [Finsupp.mem_support_iff, add_apply, he, zero_add] using hz)

end DualPart
