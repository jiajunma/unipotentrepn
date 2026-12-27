import CombUnipotent.MYD.TypedThetaGood
import CombUnipotent.MYD.StarMarkShape

/-! # Orthogonal targets in (9.31) outside the good range

The printed rule adds k to each coordinate for defect 2k. Truncating
removes k from each source signature and k from each first-column
coordinate. With data read before the cut, the required increment is 2k.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS _root_.ACResult
variable {γ : RootType} {z a : Signs} {E : ILS} {k d : ℕ} {xs : DualPart}

def bdWith (γ : RootType) (p q : ℤ) (k d : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  bd γ (p+d-k) (q+d-k) k

theorem bdWith_printed (γ : RootType) (p q : ℤ) (k : ℕ) :
    bdWith γ p q k k = bd γ p q k := by simp [bdWith]

/-- Shift the printed weight by d-k without changing the character exponent. -/
theorem bdWith_generator (γ : RootType) (p q : ℤ) (k d : ℕ) (E : ILS) :
    bdWith γ p q k d (generator E) =
      Augment.marked (ordinary γ) (bdWeight p q d E)
        (linearT (bdExponent γ p q) (linearTruncate (k,k) (generator E))) := by
  have he : bdWeight (p+d-k) (q+d-k) k E = bdWeight p q d E := by
    simp only [bdWeight,Prod.mk.injEq]; omega
  have hj : bdExponent γ (p+d-k) (q+d-k) = bdExponent γ p q := by
    unfold bdExponent; split <;> omega
  rw [bdWith,bd_generator,bdTerm,he,hj]

def bdCorrected (γ : RootType) (p q : ℤ) (k : ℕ) := bdWith γ p q k (2*k)

theorem bdCorrected_maps (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (p q : ℤ) (k : ℕ) :
    (markedSpan (ordinary γ).dual).map (bdCorrected γ p q k) ≤ markedSpan (ordinary γ) :=
  bd_maps ho _ _ _

/-- Equivalently, first truncate and then apply the implemented lift. -/
theorem bdCorrected_eq (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (p q : ℤ) (k : ℕ) :
    bdCorrected γ p q k = (linearTheta γ p q).comp (linearTruncate (k,k)) := by
  apply ext_on_generators
  intro X
  rw [bdCorrected,bdWith_generator,LinearMap.comp_apply,truncate_generator]
  split
  · next hh =>
    have he := bdWeight_cut hh p q 0
    rw [Nat.zero_add] at he
    rw [he,← bd_zero ho,bd_generator,bdTerm,Nat.cast_zero,truncate_zero,LinearMap.id_apply]
  · rw [map_zero,map_zero,map_zero]

theorem bdCorrected_zero (γ : RootType) (p q : ℤ) :
    bdCorrected γ p q 0 = bd γ p q 0 := bdWith_printed _ _ _ _

def output (γ : RootType) (z : Signs) (k : ℕ) (a : Signs) (E : ILS) : ILS :=
  intPair a :: (E.truncate ((k : ℤ),k)).charTwistCM (bdExponent γ z.1 z.2)

theorem output_unmark (γ : RootType) (z : Signs) (k : ℕ) (a : Signs) (E : ILS) :
    (output γ z k a E).unmark = a :: (E.truncate ((k : ℤ),k)).unmark := by
  rw [output,unmark_cons,abs_int,unmark_T]

theorem output_typed (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hE : MYD.Typed (ordinary γ).dual E) (hc : E.contains ((k : ℤ),k)) (a z : Signs) :
    MYD.Typed (ordinary γ) (output γ z k a E) := by
  have hm : (ordinary γ).dual = .C ∨ (ordinary γ).dual = .M := by
    rcases ho with rfl|rfl|rfl <;> decide
  have hz : Allowed (ordinary γ).dual ((k : ℤ),k) := by
    rcases hm with e|e <;> rw [e] <;> simp [Allowed,RowOK,oddFree,absPair]
  exact ⟨allowed_free ((free_iff _).mpr (by rcases ho with rfl|rfl|rfl <;> decide)) _,
    (hE.truncate hz hc).charTwistCM hm _⟩

theorem bdWith_output (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hc : E.contains ((k : ℤ),k)) (hw : bdWeight z.1 z.2 d E = Augment.double a) :
    bdWith γ z.1 z.2 k d (generator E) = generator (output γ z k a E) := by
  have ha : RowOK (ordinary γ) a := by
    rcases ho with rfl|rfl|rfl <;> simp [RowOK,ordinary,oddFree,quaternionic]
  rw [bdWith_generator,hw,truncate_generator,ite_eq_left hc,T_generator,
    Augment.marked_generator ha]
  rfl

theorem bdWith_survives (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    bdWith γ z.1 z.2 k d (generator E) ≠ 0 ↔
      E.contains ((k : ℤ),k) ∧ ∃ a, bdWeight z.1 z.2 d E = Augment.double a := by
  constructor
  · intro hn
    rw [bdWith_generator,truncate_generator] at hn
    split at hn
    · next hc =>
      have hl : Augment.Legal (ordinary γ) (bdWeight z.1 z.2 d E) := by
        by_contra ht
        rw [(Augment.invalid ht).1,LinearMap.zero_apply] at hn
        contradiction
      exact ⟨hc,_,hl.1.symm⟩
    · rw [map_zero,map_zero] at hn; contradiction
  · rintro ⟨hc,a,hw⟩
    rw [bdWith_output ho hc hw]
    simp [generator]

theorem bdWith_signature_iff (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hn : bdWith γ z.1 z.2 k d (generator E) ≠ 0) :
    (∃ F : ILS, bdWith γ z.1 z.2 k d (generator E) = generator F ∧ sig F.unmark = z) ↔
      d = 2*k := by
  obtain ⟨hc,a,hw⟩ := (bdWith_survives ho).mp hn
  rw [bdWith_output ho hc hw,← bdWeight_target hc hw,← output_unmark γ z]
  refine ⟨?_,fun ht ↦ ⟨_,rfl,ht⟩⟩
  rintro ⟨F,he,hz⟩
  have he' := congrArg forget he
  rw [forget_generator,forget_generator] at he'
  exact (fc_sig_congr (Quaternionic.basis_iff.mp he')).2.trans hz

theorem bd_printed_signature (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hn : bd γ z.1 z.2 k (generator E) ≠ 0) :
    ∃ F : ILS, bd γ z.1 z.2 k (generator E) = generator F ∧ sig F.unmark + eqPair k = z := by
  rw [← bdWith_printed] at hn ⊢
  obtain ⟨hc,a,hw⟩ := (bdWith_survives ho).mp hn
  exact ⟨_,bdWith_output ho hc hw,by rw [output_unmark]; exact bdWeight_printed hc hw⟩

theorem bdWith_fibre_iff (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hE : MYD.Typed (ordinary γ).dual E) (hxs : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) (hn : bdWith γ z.1 z.2 k d (generator E) ≠ 0) :
    bdWith γ z.1 z.2 k d (generator E) ∈ markedFibre (ordinary γ) xs z ↔ d = 2*k := by
  constructor
  · rintro ⟨F,_,_,hf,he⟩
    exact (bdWith_signature_iff ho hn).mp ⟨F,he.symm,hf⟩
  · rintro rfl
    obtain ⟨hc,a,hw⟩ := (bdWith_survives ho).mp hn
    refine ⟨_,output_typed ho hE hc a z,?_,?_,(bdWith_output ho hc hw).symm⟩
    · rw [output_unmark]
      have hs' := cut_shape (a := (k,k)) hc (by simpa [two_mul] using hs)
      exact augment_shape hxs hs' (by rw [(bdWeight_target hc hw).mpr rfl,hz])
    · rw [output_unmark]
      exact (bdWeight_target hc hw).mpr rfl

end BMSZ.Orbit.MYD.Theta
