import CombUnipotent.MYD.StarMarkFibre
import CombUnipotent.MYD.TypedAugment

/-! # The quaternionic lifts of (9.31) and (9.32) in the good range -/

namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {xs : DualPart} {z a : Signs} {E : ILS} {F G : SYD}

theorem naive_congr (hp : point F = point G) (s : Kind) (z : Signs) :
    viaNaive s F z basis = viaNaive s G z basis := by
  obtain ⟨hf,hs⟩ := fc_sig_congr hp
  have he : base F = base G := by rw [base,base,hf,hs]
  rw [viaNaive,viaNaive,he]
  split
  · exact Quaternionic.basis_iff.mpr (point_cons hp _)
  · rfl

/-- The signed naive lift of §10 on arbitrary integral cycles. -/
noncomputable def signedNaive (s : Kind) (z : Signs) : SYD.Cycle →ₗ[ℤ] SYD.Cycle :=
  Finsupp.linearCombination ℤ fun x : SYD.Point ↦ viaNaive s (Classical.choose x.property) z basis

theorem signedNaive_basis (s : Kind) (z : Signs) (F : SYD) :
    signedNaive s z (basis F) = viaNaive s F z basis := by
  rw [signedNaive,basis,Finsupp.linearCombination_single,one_smul]
  exact naive_congr (Subtype.ext (Classical.choose_spec (point F).property)) _ _

/-- The quaternionic operator, extended by positive marking after the
signed lift. The domain for the theta formula has type s.dual. -/
noncomputable def starLift (s : Kind) (z : Signs) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  putMarks.comp ((signedNaive s z).comp forget)

theorem starLift_forget (s : Kind) (z : Signs) (v : MarkedCycle) :
    forget (starLift s z v) = signedNaive s z (forget v) := forget_putMarks _

theorem starLift_generator (s : Kind) (z : Signs) (E : ILS) :
    starLift s z (generator E) = putMarks (viaNaive s E.unmark z basis) := by
  rw [starLift,LinearMap.comp_apply,LinearMap.comp_apply,forget_generator,signedNaive_basis]

theorem starLift_span (s : Kind) (z : Signs) :
    (markedSpan s.dual).map (starLift s z) ≤ markedSpan s := by
  apply maps_span
  intro E hE
  rw [starLift_generator,viaNaive]
  split
  · next h =>
    rw [putMarks_basis]
    exact generator_mem (positive_typed (show SYD.Typed s (_ :: E.unmark) from ⟨h.2,hE.signed⟩))
  · rw [map_zero]; exact Submodule.zero_mem _

/-- Twice the new first pair in (9.31) with zero excess. Use integer
differences before testing validity, so negative coordinates give zero. -/
def starWeight (z : Signs) (E : ILS) : ℤ × ℤ :=
  (2 * ((z.1 : ℤ) - E.sign.1 - E.firstColSign.2),
   2 * ((z.2 : ℤ) - E.sign.2 - E.firstColSign.1))

theorem starWeight_eq (z : Signs) (E : ILS) (a : Signs) :
    starWeight z E = Augment.double a ↔ base E.unmark + a = z := by
  simp only [starWeight,unmark_sig,unmark_fc,Augment.double,base,Prod.ext_iff,
    Prod.fst_add,Prod.snd_add]
  omega

theorem starLift_augment (hq : quaternionic s) (hE : Typed s.dual E) (z : Signs) :
    starLift s z (generator E) = Augment.marked s (starWeight z E) (generator E) := by
  rw [starLift_generator]
  by_cases hl : Augment.Legal s (starWeight z E)
  · obtain ⟨a,ha,ht⟩ := (Augment.legal_iff _ _).mp hl
    rw [ha,Augment.marked_generator ht,naive_add ((starWeight_eq _ _ _).mp ha) ht,
      putMarks_basis]
    change generator (intPair a :: positive E.unmark) = _
    rw [hE.star_positive (by rwa [quaternionic_dual])]
  · rw [(Augment.invalid hl).1,LinearMap.zero_apply,viaNaive]
    split
    · next h =>
      exact (hl ((Augment.legal_iff _ _).mpr
        ⟨_,(starWeight_eq _ _ _).mpr (sub_add h.1),h.2⟩)).elim
    · rw [map_zero]

/-- Both versions of the excess in §9.5 vanish for quaternionic good descent. -/
theorem star_delta (hq : quaternionic s) (h : Situation s xs F) :
    (cols F).sum = xs.tail.sum ∧ first (cols F) = second xs := by
  obtain ⟨hr,he⟩ := h.naive (.inr hq)
  have := sum_split xs
  rw [first_cols]
  exact ⟨by omega,hr⟩

/-- A successful term has the target complex shape and real form in (9.30). -/
theorem starLift_target (hq : quaternionic s) (h : Situation s xs E.unmark)
    (hz : z.1 + z.2 = xs.sum) :
    starLift s z (generator E) = 0 ∨ starLift s z (generator E) ∈ markedFibre s xs z := by
  rw [starLift_generator,viaNaive]
  split
  · next ha =>
    have hd := (star_delta hq h).1
    obtain ⟨ht,hz',_⟩ := naive_target h.typed ha.1 ha.2
    exact .inr (putMarks_mem ⟨_,ht,h.grow_shape (by omega) hz (sub_add ha.1),hz',rfl⟩)
  · exact .inl (map_zero _)

/-- In (9.32) the D* sum has only j = 0. Its doubled parameter is the
difference of the first two column heights in each coordinate. -/
theorem starLift_D (h : Situation .Dstar xs E.unmark) (hn : xs.sum % 2 = 0)
    (ht : Typed .Cstar E) :
    starLift .Dstar (eqPair (xs.sum/2)) (generator E) =
      Augment.marked .Dstar (↑(first xs - second xs),↑(first xs - second xs)) (generator E) := by
  have hb : (base E.unmark).1 = (base E.unmark).2 := h.typed.free_difference rfl
  have hs := base_total E.unmark
  obtain ⟨hu,he⟩ := h.naive (.inr rfl)
  obtain ⟨_,hk,hk',hr⟩ := h.quaternionic_data rfl hn
  have := second_le_first h.part.sorted
  let n := (first xs - second xs)/2
  have ha : base E.unmark + eqPair n = eqPair (xs.sum/2) := by
    simp only [eqPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add,n]; omega
  have hw : Augment.double (eqPair n) =
      ((↑(first xs - second xs) : ℤ), (↑(first xs - second xs) : ℤ)) := by
    simp only [Augment.double,eqPair,n,Prod.ext_iff]; omega
  rw [starLift_augment (s := .Dstar) rfl ht,(starWeight_eq _ _ _).mpr ha,hw]

end BMSZ.Orbit.MYD
