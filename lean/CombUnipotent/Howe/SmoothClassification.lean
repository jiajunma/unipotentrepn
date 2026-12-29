import CombUnipotent.Howe.SmoothDescent

/-! # JAMS 5.2 and 3.16 on the smooth models with explicit counting hypotheses -/

namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting BMSZ.Construction DualPart
open BMSZ.Analysis (Kind)
open BMSZ.Howe.SmoothTower
open scoped Classical
open BMSZ.Theory.Paper.Howe BMSZ.Orbit.MYD BMSZ.Theory.GoodTower

/-- The two outputs are continuously equivariantly isomorphic exactly for equal labels.
The irreducibility and cycle hypotheses for one normalized choice suffice. -/
theorem ordinary_injective (P Q : Choices) {ac : DualPart → Kind → Signs → (tower P).A → ILS.MarkedCycle}
    (hc : (recursion P).Cycles ac)
    {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)
    (t u : Construction.Labels xs s z) :
  Nonempty (Action.Match ((tower P).rep s z ((recursion P).parameter h hr z t))
        ((tower Q).rep s z ((recursion Q).parameter h hr z u))) ↔ t = u := by
  have mem (v : Construction.Labels xs s z) :
      (recursion P).parameter h hr z v ∈ (tower P).cw s z := by
    let a := nodeEquiv h hr z v.1
    let e := v.2.castLE (twists_le xs s)
    have hdet := (recursion P).det_irr (hc.irr a.val) e
    change (tower P).Irr a.val.kind a.val.sign
      ((recursion P).parameter h hr z v) at hdet
    rw [a.property.1, a.property.2] at hdet
    exact hdet.1
  rw [← parameter_independent P Q h hr z u]
  change Nonempty (Action.Match
    ((tower P).rep s z ((recursion P).parameter h hr z t))
    ((tower P).rep s z ((recursion P).parameter h hr z u))) ↔ t = u
  constructor
  · intro hm
    apply smooth_injective P (recursion P) hc h hr z
    exact ((BMSZ.Howe.SmoothTower.models P).atlas s z).separate
      _ (mem t) _ (mem u) hm
  · intro htu
    subst u
    exact ⟨matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)⟩

/-- A map into the specified packet that computes the actual parameters exhausts it
under the upper bound for this same packet. -/
theorem ordinary_exhaust (P : Choices) {ac : DualPart → Kind → Signs → (tower P).A → ILS.MarkedCycle}
    (hc : (recursion P).Cycles ac)
    {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)
    (hz : Counting.Form xs s z) {U : Type} [Finite U]
    (f : Construction.Labels xs s z → U) (incl : U → (tower P).A)
    (hi : ∀ t, incl (f t) = (recursion P).parameter h hr z t)
    (hu : Nat.card U ≤ Nat.card (Construction.Labels xs s z)) :
  Function.Bijective f ∧ Construction.count? xs s z = some (Nat.card U) := by
  refine exhaust h hz ?_ hu
  intro t u e
  apply smooth_injective P (recursion P) hc h hr z
  rw [← hi t, ← hi u, e]

/-- The ordinary presentation supplies the two inputs of 5.1 for the smooth recursion. -/
theorem ordinary_classification (P : Choices) {M : LiftPlan} {C : Charts (tower P)}
    (m : OrdinarySeries M C (recursion P))
    {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)
    (hz : Counting.Form xs s z)
    [Finite (C.Unip xs s z)] (hu : Nat.card (C.Unip xs s z) ≤ Nat.card (Construction.Labels xs s z)) :
  C.Classification xs s z (m.lift h hr z) (OrdinarySeries.prediction h hr z) := by
  refine Charts.classify (exhaust h hz ?_ hu) (m.entry_at h hr z)
  intro t u e
  apply smooth_injective P (recursion P) m.cycles h hr z
  exact congrArg Subtype.val e

/-- For the quaternionic series the weak diagrams separate the labels. Their range is
the entire signed fibre once the stated upper bound holds. -/
theorem star_classification {T : Tower} {M : LiftPlan} {C : Charts T} (m : StarSeries M C)
    {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (hq : quaternionic s) (z : Signs)
    (hz : Counting.Form xs s z)
    [Finite (C.Unip xs s z)] (hu : Nat.card (C.Unip xs s z) ≤ Nat.card (Construction.Labels xs s z)) :
  C.Classification xs s z (m.lift h hq z) (fun t ↦ putMarks (starEquiv h hq z t).val) ∧
      Function.Injective (StarSeries.weak C (xs := xs) (s := s) (z := z)) ∧
      Set.range (StarSeries.weak C (xs := xs) (s := s) (z := z)) =
        _root_.Quaternionic.Fibre s (bvCols xs (root s)) z := by
  have hr : Construction.Realized h z (m.lift h hq z) :=
    Or.inr ⟨hq, StarSeries.weak C, m.diagram h hq z⟩
  have he := exhaust h hz hr.injective hu
  refine ⟨Charts.classify he (m.entry h hq z), ?_, ?_⟩
  · intro a b e
    obtain ⟨x, rfl⟩ := he.1.2 a
    obtain ⟨y, rfl⟩ := he.1.2 b
    rw [m.diagram, m.diagram] at e
    exact congrArg (m.lift h hq z)
      ((starEquiv h hq z).injective (Subtype.ext e))
  · ext L
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := he.1.2 a
      rw [m.diagram]
      exact (starEquiv h hq z x).property
    · intro hL
      obtain ⟨x, hx⟩ := (starEquiv h hq z).surjective ⟨L, hL⟩
      exact ⟨m.lift h hq z x, by rw [m.diagram, hx]⟩

/-- The six good-parity cases on the smooth tower, for the recursion presented by g.
This does not construct the packet comparison or establish the bound. -/
theorem classification (P : Choices) {M : LiftPlan} {C : Charts (tower P)}
    (g : GoodPacket M C)
    {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (z : Signs)
    (hz : Counting.Form xs s z)
    [Finite (C.Unip xs s z)] (hu : Nat.card (C.Unip xs s z) ≤ Nat.card (Construction.Labels xs s z)) :
  C.Classification xs s z (g.lift h z) (GoodPacket.prediction h z) := by
  refine Charts.classify (exhaust h hz ?_ hu) (g.theorem_3_16_a h z)
  unfold GoodPacket.lift
  split
  · rename_i q
    have hr : Construction.Realized h z (g.star.lift h q z) :=
      Or.inr ⟨q, StarSeries.weak C, g.star.diagram h q z⟩
    exact hr.injective
  · rename_i q
    intro x y e
    apply smooth_injective P g.r g.ordinary.cycles h (Bool.eq_false_iff.mpr q) z
    exact congrArg Subtype.val e

end BMSZ.Theory.Paper.Howe
