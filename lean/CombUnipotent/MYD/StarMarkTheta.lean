import CombUnipotent.MYD.StarMarkShape

/-! # The full quaternionic operators for arbitrary nonnegative defect

Write δ = 2k. On the C* side the printed correction is k, whereas
recovering the target signature requires 2k. On the D* side retain all
k+1 even truncations. The maps use the same integral domain as (9.27).
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
variable {s : Kind} {xs : DualPart} {E : ILS} {z : Signs} {k d j : ℕ}

theorem markedFibre_signature (h : generator E ∈ markedFibre s xs z) : sig E.unmark = z := by
  obtain ⟨F,_,_,hs,he⟩ := h
  have hf := congrArg forget he
  rw [forget_generator,forget_generator] at hf
  exact (fc_sig_congr (Quaternionic.basis_iff.mp hf)).2.symm.trans hs

/-- Third line of (9.31), allowing the additive parameter d to vary. -/
def cStarTerm (z : Signs) (k d : ℕ) (E : ILS) : MarkedCycle :=
  Augment.marked .Cstar (bdWeight z.1 z.2 d E) (linearTruncate (k,k) (generator E))

theorem cStarTerm_pad (z : Signs) (k d : ℕ) (E : ILS) :
    cStarTerm z k d E.pad = cStarTerm z k d E := by
  simp only [cStarTerm,bdWeight,sign_pad,firstColSign_pad,generator,pad_marked]

def cStarWith (z : Signs) (k d : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  Finsupp.linearCombination ℤ fun x : MarkedPoint ↦ cStarTerm z k d (Classical.choose x.property)

theorem cStarWith_generator (z : Signs) (k d : ℕ) (E : ILS) :
    cStarWith z k d (generator E) = cStarTerm z k d E := by
  rw [cStarWith,generator,Finsupp.linearCombination_single,one_smul]
  exact ILS.of_pad (cStarTerm_pad z k d) (Subtype.ext (Classical.choose_spec E.marked.property))

/-- Third line of (9.31) with the weight correction forced by the signature. -/
def cStar (z : Signs) (k : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  cStarWith z k (2*k)

theorem cStar_cut (z : Signs) (k : ℕ) {v : MarkedCycle} (hv : v ∈ markedSpan .Dstar) :
    cStar z k v = starLift .Cstar z (linearTruncate (k,k) v) := by
  refine ext_on_typed (f := cStar z k)
    (g := (starLift .Cstar z).comp (linearTruncate (k,k))) ?_ hv
  intro X hX
  rw [cStar,cStarWith_generator,cStarTerm,LinearMap.comp_apply,truncate_generator]
  split
  · next he =>
    have ht : Typed .Dstar (X.truncate (k,k)) :=
      hX.truncate ((allowed_int .Dstar (k,k)).mpr rfl) he
    rw [starLift_augment (s := .Cstar) rfl ht]
    have hw := bdWeight_cut he z.1 z.2 0
    simp only [Nat.zero_add,bdWeight,Nat.cast_zero,add_zero] at hw
    rw [show bdWeight z.1 z.2 (2*k) X = starWeight z (X.truncate (k,k)) from hw]
  · rw [map_zero,map_zero]

theorem cStar_zero (z : Signs) {v : MarkedCycle} (hv : v ∈ markedSpan .Dstar) :
    cStar z 0 v = starLift .Cstar z v := by
  rw [cStar_cut z 0 hv,Nat.cast_zero,truncate_zero,LinearMap.id_apply]

theorem cStar_maps (z : Signs) (k : ℕ) :
    (markedSpan .Dstar).map (cStar z k) ≤ markedSpan .Cstar := by
  rintro _ ⟨v,hv,rfl⟩
  rw [cStar_cut z k hv]
  exact starLift_span _ _ (Submodule.mem_map_of_mem
    (truncate_maps ((allowed_int .Dstar (k,k)).mpr rfl) (Submodule.mem_map_of_mem hv)))

theorem cStar_target (hp : Partition (orthogonal .Cstar) xs) (ht : Typed .Dstar E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) :
    cStar z k (generator E) = 0 ∨ cStar z k (generator E) ∈ markedFibre .Cstar xs z := by
  rw [cStar_cut z k (generator_mem ht),truncate_generator]
  split
  · next he =>
    rw [two_mul] at hs
    exact starLift_target (s := .Cstar) rfl
      (cut_situation (a := (k,k)) rfl hp ht rfl he hs) hz
  · exact Or.inl (map_zero _)

/-- The full correction is necessary as well as sufficient on every nonzero term. -/
theorem cStarWith_target_iff (hp : Partition (orthogonal .Cstar) xs) (ht : Typed .Dstar E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) (hn : cStarWith z k d (generator E) ≠ 0) :
    cStarWith z k d (generator E) ∈ markedFibre .Cstar xs z ↔ d = 2*k := by
  refine ⟨fun hm ↦ ?_,fun hd ↦ ?_⟩
  · rw [cStarWith_generator,cStarTerm,truncate_generator] at hn hm
    split at hn
    · next he =>
      by_cases hl : Augment.Legal .Cstar (bdWeight z.1 z.2 d E)
      · obtain ⟨a,hw,ha⟩ := (Augment.legal_iff _ _).mp hl
        rw [ite_eq_left he,hw,Augment.marked_generator ha] at hm
        have hu := markedFibre_signature hm
        rw [unmark_cons,abs_int] at hu
        exact (bdWeight_target he hw).mp hu
      · exact (hn (by rw [(Augment.invalid hl).1,LinearMap.zero_apply])).elim
    · exact (hn (map_zero _)).elim
  · subst d
    exact (cStar_target hp ht hs hz).resolve_left hn

/-- Even cuts in the third line of (9.32). -/
def dIndex (k j : ℕ) : Signs := (2*j,2*(k-j))

theorem dIndex_ok (k j : ℕ) : RowOK .Cstar (dIndex k j) := by
  simp [dIndex,RowOK,bothEven,oddFree,quaternionic]

def dStarTerm (xs : DualPart) (k j : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  let u : ℤ := first xs - (second xs : ℤ)
  (Augment.marked .Dstar (u,u)).comp (linearTruncate (intPair (dIndex k j)))

def dStar (xs : DualPart) (k : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  ∑ j ∈ Finset.range (k+1), dStarTerm xs k j

theorem dStar_maps (xs : DualPart) (k : ℕ) :
    (markedSpan .Cstar).map (dStar xs k) ≤ markedSpan .Dstar := by
  rintro _ ⟨v,hv,rfl⟩
  rw [dStar,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  exact Augment.marked_span .Dstar _ (Submodule.mem_map_of_mem
    (truncate_maps ((allowed_int _ _).mpr (dIndex_ok k i)) (Submodule.mem_map_of_mem hv)))

theorem dStar_zero (h : Situation .Dstar xs E.unmark) (hn : xs.sum % 2 = 0)
    (ht : Typed .Cstar E) :
    dStar xs 0 (generator E) = starLift .Dstar (eqPair (xs.sum/2)) (generator E) := by
  rw [starLift_D h hn ht]
  simp [dStar,dStarTerm,dIndex,intPair,truncate_zero,
    Nat.cast_sub (second_le_first h.part.sorted)]

theorem dStarTerm_target (hp : Partition (orthogonal .Dstar) xs) (ht : Typed .Cstar E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hn : xs.sum % 2 = 0) (hj : j ≤ k) :
    dStarTerm xs k j (generator E) = 0 ∨
      dStarTerm xs k j (generator E) ∈ markedFibre .Dstar xs (eqPair (xs.sum/2)) := by
  rw [dStarTerm]
  dsimp only
  rw [LinearMap.comp_apply,truncate_generator]
  split
  · next he =>
    have ht' := ht.truncate ((allowed_int _ _).mpr (dIndex_ok k j)) he
    rw [show 2*k = (dIndex k j).1 + (dIndex k j).2 by simp only [dIndex]; omega] at hs
    have hh := cut_situation (s := .Dstar) rfl hp ht (dIndex_ok k j) he hs
    rw [← Nat.cast_sub (second_le_first hp.sorted),← starLift_D hh hn ht']
    exact starLift_target rfl hh (by simp only [eqPair]; omega)
  · exact Or.inl (map_zero _)

theorem dStar_target (hp : Partition (orthogonal .Dstar) xs) (ht : Typed .Cstar E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail)) (hn : xs.sum % 2 = 0) :
    dStar xs k (generator E) ∈ Submodule.span ℤ
      (markedFibre .Dstar xs (eqPair (xs.sum/2))) := by
  rw [dStar,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j hj
  rcases dStarTerm_target hp ht hs hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with h|h
  · rw [h]; exact Submodule.zero_mem _
  · exact Submodule.subset_span h

end BMSZ.Orbit.MYD.Theta
