import CombUnipotent.Analysis.IntegralCycleReflectionTwists

/-!
# The comparison (10.2) in the full orbitwise Grothendieck groups

The first marked comparison is needed for the nonvanishing in Lemma 10.4.
For the second comparison it suffices to know the ranks of the prediction.
The second integral class may have arbitrary stabilizer constituents.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS BMSZ.Cayley.KS
open scoped Classical Fibres

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- The marked input to the second lift is sufficient. No marking of the
second output is used in the argument from (10.5) to (10.7). -/
theorem weak_second (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : Signs × Bool → MarkedCycle) (b : Signs × Bool → SYD.Cycle)
    (h₁ : ∀ i ∈ tests s xs.sum, 0 ≤ a i ∧ a i ≤ formula s xs q i.1 (source v i.2))
    (h₂ : ∀ i ∈ tests s xs.sum, b i ≤ forget (secondMap s xs q i.1 (a i)))
    (ht : ∑ i ∈ tests s xs.sum, b i = doubleFactor s • InducedWeak s xs q v) :
    ∀ i ∈ tests s xs.sum, a i = formula s xs q i.1 (source v i.2) ∧
      b i = forget (secondMap s xs q i.1 (a i)) := by
  have hc (i) (hi : i ∈ tests s xs.sum) := by
    have hu : Bounds s xs q i.1 (source v i.2) (a i) (secondMap s xs q i.1 (a i)) :=
      ⟨(h₁ i hi).1,(h₁ i hi).2,le_rfl⟩
    obtain ⟨hp,hr,hs⟩ := test_data h.part h.star_even hv hi
    exact hu.compare h.good h.part h.size h.row hp hr hs
  have hm (i) (hi : i ∈ tests s xs.sum) :
      forget (secondMap s xs q i.1 (a i)) ≤ target s xs q v i :=
    Finsupp.mapDomain_mono (f := forgetPoint) (hc i hi).1
  have hu (i) (hi : i ∈ tests s xs.sum) := (h₂ i hi).trans (hm i hi)
  have he := (Finset.sum_eq_sum_iff_of_le hu).mp (by
    rw [ht,sum_target,prop_10_5_formula h.good h.part h.size h.row h.star_even hv]
    rfl)
  intro i hi
  have hw := le_antisymm (hm i hi) ((he i hi).symm ▸ h₂ i hi)
  exact ⟨((hc i hi).2 (congrArg IntegralCycle.degree hw)).1,(he i hi).trans hw.symm⟩

/-- Three actual classes and the predicted upper bound on the same real form. -/
structure LiftClasses where
  α : Type
  B : Fibres α
  orbit : α → SYD.Point
  injective : Function.Injective orbit
  integral : B.K
  smooth : B.K
  algebraic : B.K
  predicted : B.K

namespace LiftClasses

variable (a : LiftClasses)

def weak : a.B.K →ₗ[ℤ] SYD.Cycle :=
  (Finsupp.lmapDomain ℤ ℤ a.orbit).comp a.B.weak

def Upper : Prop :=
  a.integral ≤ a.smooth ∧ a.smooth ≤ a.algebraic ∧ a.algebraic ≤ a.predicted

def Agree : Prop :=
  a.integral = a.predicted ∧ a.smooth = a.predicted ∧ a.algebraic = a.predicted

variable {a}

theorem Upper.le (h : a.Upper) : a.integral ≤ a.predicted :=
  h.1.trans (h.2.1.trans h.2.2)

theorem Upper.weak_le (h : a.Upper) : a.weak a.integral ≤ a.weak a.predicted :=
  Finsupp.mapDomain_mono (f := a.orbit) (Fibres.Below.weak_le (B := a.B) h.le)

theorem Upper.agree (h : a.Upper) (he : a.weak a.integral = a.weak a.predicted) : a.Agree := by
  have ha := Fibres.Below.eq_of_weak (B := a.B) h.le
    (Finsupp.mapDomain_injective a.injective he)
  exact ⟨ha,le_antisymm (h.2.1.trans h.2.2) (ha ▸ h.1),
    le_antisymm h.2.2 (ha ▸ h.1.trans h.2.1)⟩

open Moment.Cycle.Stabilizer

/-- Instantiate the comparison by the open orbit stabilizers. -/
def stabilizers {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
    (c : ClassicalSpace.PolarOrbit.Cover G C) (O : OrbitRanks V xs)
    (x y z d : (full c O).K) : LiftClasses :=
  ⟨O.points,full c O,Subtype.val,Subtype.val_injective,x,y,z,d⟩

/-- Both successive lifts in the full bundle groups. All upper bounds are
required only in the ordinary convergence range, also in (10.4). -/
theorem theorem_10_2 (h : Setup s xs q) {μ : ℝ}
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → LiftClasses) (z : Signs × Bool → MarkedCycle)
    (h₁ : ∀ i ∈ tests s xs.sum, 0 < μ + (xs.sum : ℝ) - s.dual.nu (q.1+q.2 : ℕ) →
      (a i).Upper ∧ 0 ≤ z i ∧ z i ≤ formula s xs q i.1 (source v i.2) ∧
      (a i).weak (a i).integral = forget (z i) ∧
      (a i).weak (a i).predicted = forget (formula s xs q i.1 (source v i.2)))
    (h₂ : ∀ i ∈ tests s xs.sum,
      s.nu xs.sum - ((finalSig s xs q).1+(finalSig s xs q).2 : ℕ) <
        ((q.1+q.2 : ℕ) : ℝ) - s.nu xs.sum -
          loss s.delta (μ + xs.sum - s.dual.nu (q.1+q.2 : ℕ)) →
      (b i).Upper ∧ (b i).weak (b i).predicted = forget (secondMap s xs q i.1 (z i)))
    (ht : ∑ i ∈ tests s xs.sum, (b i).weak (b i).integral =
      doubleFactor s • InducedWeak s xs q v) :
    ∀ i ∈ tests s xs.sum, (a i).Agree ∧ (b i).Agree := by
  have hd (i) (hi : i ∈ tests s xs.sum) :=
    h.convergence hμ (test_data h.part h.star_even hv hi).1
      (test_data h.part h.star_even hv hi).2.1
  have ha (i) (hi : i ∈ tests s xs.sum) := h₁ i hi (hd i hi).1
  have hb (i) (hi : i ∈ tests s xs.sum) := h₂ i hi (hd i hi).2.2.2
  have he := weak_second h hv z (fun i ↦ (b i).weak (b i).integral)
    (fun i hi ↦ ⟨(ha i hi).2.1,(ha i hi).2.2.1⟩)
    (fun i hi ↦ (hb i hi).1.weak_le.trans_eq (hb i hi).2) ht
  intro i hi
  obtain ⟨h₀,_,_,hs,hp⟩ := ha i hi
  obtain ⟨hz,hw⟩ := he i hi
  exact ⟨h₀.agree (hs.trans ((congrArg forget hz).trans hp.symm)),
    (hb i hi).1.agree (hw.trans (hb i hi).2.symm)⟩

end LiftClasses

end BMSZ.Analysis.SectionTen
