import CombUnipotent.MYD.ThetaCoeffCut

/-! # Coefficients of the corrected (9.31) in B and D -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
open scoped Classical
variable {γ : RootType} {E F : ILS} {z : Signs} {k : ℕ} {xs : DualPart}

/-- Undo the target character on the tail, then compare the surviving marks.
The new pair itself must have nonnegative markings. -/
def BDMarks (γ : RootType) (z : Signs) (E F : ILS) : Prop :=
  mark F = intPair (hd F.unmark) ∧
    CutMarks E (ILS.charTwistCM F.tail (bdExponent γ z.1 z.2))

theorem bd_marks_iff (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (he : Typed (ordinary γ).dual E) (hf : Typed (ordinary γ) F) :
    BDMarks γ z E F ↔ (0 ≤ (mark F).1 ∧ 0 ≤ (mark F).2) ∧
      ILS.marked E.tail =
        ILS.marked (ILS.charTwistCM F.tail (bdExponent γ z.1 z.2)).tail := by
  have hm : (ordinary γ).dual = .C ∨ (ordinary γ).dual = .M := by
    rcases ho with rfl|rfl|rfl <;> decide
  have hn {X : ILS} (h : Typed (ordinary γ).dual X) : negMark X = (0,0) := by
    have hnf : ¬free (ordinary γ).dual := by
      rcases hm with hx|hx <;> simp [hx,free,oddFree]
    have hu := h.head.2.resolve_left hnf
    exact Prod.ext (min_eq_right hu.1) (min_eq_right hu.2)
  have ht : Typed (ordinary γ).dual F.tail := by
    cases F with
    | nil => trivial
    | cons _ _ => exact hf.2
  rw [BDMarks,CutMarks,hn he,hn (ht.charTwistCM hm _),and_iff_right rfl]
  apply and_congr_left'
  rw [← abs_mark]
  simp only [intPair,absPair,Prod.ext_iff]
  omega

theorem bd_match_iff :
    CutTail (eqPair k) E.unmark F.unmark ∧ BDMarks γ z E F ↔
      E.contains ((k : ℤ),k) ∧
      (output γ z k (hd F.unmark) E).marked = F.marked := by
  let j := bdExponent γ z.1 z.2
  have hu : (ILS.charTwistCM F.tail j).unmark = F.unmark.tail := by
    rw [unmark_T,unmark_tail]
  have he := cut_tail_iff (E := E) (F := F) (a := eqPair k) hu
  have he' : (output γ z k (hd F.unmark) E).marked = F.marked ↔
      intPair (hd F.unmark) = mark F ∧
      (E.truncate ((k : ℤ),k)).marked = (ILS.charTwistCM F.tail j).marked := by
    rw [output,mark_tail_iff]
    exact and_congr_right fun _ ↦ marked_T_iff j
  rw [he',BDMarks]
  change E.contains ((k : ℤ),k) ∧
    (E.truncate ((k : ℤ),k)).marked = (ILS.charTwistCM F.tail j).marked ↔ _ at he
  rw [and_left_comm,← he,and_left_comm]
  exact and_congr_right fun _ ↦ and_congr_left' eq_comm

/-- The missing first pair is forced by the signed relation, before testing marks. -/
theorem bd_cut_weight (hc : E.contains ((k : ℤ),k))
    (ht : CutTail (eqPair k) E.unmark F.unmark) :
    bdWeight (sig F.unmark).1 (sig F.unmark).2 (2*k) E = Augment.double (hd F.unmark) := by
  have hp := (contains_unmark (a := eqPair k) hc).2.trans ht.2.symm
  obtain ⟨hf,hs⟩ := fc_sig_congr hp
  have he : base (E.truncate ((k : ℤ),k)).unmark + hd F.unmark = sig F.unmark := by
    have hb : base (E.truncate (intPair (eqPair k))).unmark = base F.unmark.tail := by
      rw [base,base,hf,hs]
    rw [show ((k : ℤ),(k : ℤ)) = intPair (eqPair k) from rfl,hb,add_comm,← sig_cons]
    exact (fc_sig_congr (point_pad _)).2
  have hw := bdWeight_cut hc (sig F.unmark).1 (sig F.unmark).2 0
  rw [Nat.zero_add] at hw
  rw [hw]
  simpa only [bdWeight,starWeight,Nat.cast_zero,add_zero] using (starWeight_eq _ _ _).mpr he

/-- No width, shape, or regularity hypotheses enter this local test. -/
theorem bd_coeff_cut (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (E F : ILS) (k : ℕ) :
    let z := sig F.unmark
    bdCorrected γ z.1 z.2 k (generator E) F.marked =
      if CutTail (eqPair k) E.unmark F.unmark ∧ BDMarks γ z E F then 1 else 0 := by
  intro z
  rw [bdCorrected]
  split
  · next h =>
    obtain ⟨hc,he⟩ := bd_match_iff.mp h
    rw [bdWith_output ho hc (bd_cut_weight hc h.1),generator,he,Finsupp.single_eq_same]
  · next hn =>
    by_cases hz : bdWith γ z.1 z.2 k (2*k) (generator E) = 0
    · rw [hz]; rfl
    obtain ⟨hc,a,hw⟩ := (bdWith_survives ho).mp hz
    rw [bdWith_output ho hc hw,generator]
    apply Finsupp.single_eq_of_ne
    intro he
    have hp := marked_point_congr he.symm
    rw [output_unmark] at hp
    have ha : a = hd F.unmark := point_head hp
    subst a
    exact hn (bd_match_iff.mpr ⟨hc,he.symm⟩)

/-- On fixed shapes signed descent forces the balanced cut (k,k). -/
theorem bd_coeff (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : xs.SortedGE) (he : Typed (ordinary γ).dual E) (hf : Typed (ordinary γ) F)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F.unmark xs) :
    let z := sig F.unmark
    bdCorrected γ z.1 z.2 k (generator E) F.marked =
      if Descends F.unmark E.unmark ∧ BDMarks γ z E F then 1 else 0 := by
  intro z
  rw [bd_coeff_cut ho]
  apply if_congr _ rfl rfl
  apply and_congr_left'
  refine ⟨CutTail.descends,fun h ↦ ?_⟩
  obtain ⟨ha,hh⟩ := h.split (s := ordinary γ) hp he.signed hf.signed hs ht
  have hu : oddFree (ordinary γ).dual = false := by rcases ho with rfl|rfl|rfl <;> rfl
  simp only [RowOK,hu,Bool.false_eq_true,ite_false] at ha
  rw [show eqPair k = sig E.unmark - sig F.unmark.tail by simp only [eqPair,Prod.ext_iff]; omega]
  exact h.cut

end BMSZ.Orbit.MYD.Theta
