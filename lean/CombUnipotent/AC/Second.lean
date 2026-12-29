import CombUnipotent.Analysis.IntegralCycleReflectionComparison

/-! # Recovering full associated cycles from the summed weak identity

The argument of JAMS 10.2 after the two geometric estimates works for
arbitrary stabilizer representations. It uses rank only on a positive
difference. The nonvanishing assumption is restricted to the interval
between zero and the first prediction.
-/

noncomputable section
namespace BMSZ.AC
open Analysis.SectionTen Cayley.KS
open scoped Fibres

variable {I : Type} (S : Finset I) (a b : I → LiftClasses)
  (L : ∀ i, (a i).B.K →+ (b i).B.K)

def Detects (a b : LiftClasses) (L : a.B.K →+ b.B.K) : Prop :=
  ∀ x, 0 ≤ x → x ≤ a.predicted → L x = 0 → x = 0

/-- All three lifts agree at both stages of a finite family, subject to
the displayed geometric inequalities, detection and summed equality. -/
def SecondComparison : Prop :=
  (∀ i ∈ S, (a i).Upper ∧ 0 ≤ (a i).integral) →
  (∀ i ∈ S, (b i).Upper ∧ (b i).predicted = L i (a i).integral) →
  (∀ i ∈ S, Monotone (L i) ∧ Detects (a i) (b i) (L i)) →
  (∑ i ∈ S, (b i).weak (b i).integral) =
    (∑ i ∈ S, (b i).weak (L i (a i).predicted)) →
  ∀ i ∈ S, (a i).Agree ∧ (b i).Agree

theorem weak_mono (a : LiftClasses) : Monotone a.weak := fun _ _ h ↦
  Finsupp.mapDomain_mono (f := a.orbit) (Fibres.Below.weak_le (B := a.B) h)

theorem recover {a : LiftClasses} {x y : a.B.K} (h : x ≤ y) (e : a.weak x = a.weak y) :
    x = y :=
  Fibres.Below.eq_of_weak (B := a.B) h (Finsupp.mapDomain_injective a.injective e)

/-- The total equality is imposed only after applying the weak class
map. Each index may use a different stabilizer group at either stage. -/
theorem second_comparison : SecondComparison S a b L := by
  intro h₁ h₂ hL he
  have ht (i) (hi : i ∈ S) : (b i).predicted ≤ L i (a i).predicted := by
    rw [(h₂ i hi).2]
    exact (hL i hi).1 (h₁ i hi).1.le
  have hw (i) (hi : i ∈ S) :
      (b i).weak (b i).integral ≤ (b i).weak (L i (a i).predicted) :=
    weak_mono _ ((h₂ i hi).1.le.trans (ht i hi))
  intro i hi
  obtain ⟨ha,hpos⟩ := h₁ i hi
  obtain ⟨hb,hbL⟩ := h₂ i hi
  have e := recover (a := b i) (hb.le.trans (ht i hi))
    ((Finset.sum_eq_sum_iff_of_le hw).mp he i hi)
  have hu := le_antisymm (ht i hi) (e ▸ hb.le)
  have hk : L i ((a i).predicted - (a i).integral) = 0 := by
    rw [map_sub,← hbL,hu,sub_self]
  have hf := (hL i hi).2 _ (sub_nonneg.mpr ha.le) (sub_le_self _ hpos) hk
  exact ⟨ha.agree (congrArg (a i).weak (sub_eq_zero.mp hf).symm),
    hb.agree (congrArg (b i).weak (e.trans hu.symm))⟩

end BMSZ.AC
