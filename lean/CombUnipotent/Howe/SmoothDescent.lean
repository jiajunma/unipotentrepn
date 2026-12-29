import CombUnipotent.Howe.SmoothRows
import CombUnipotent.Howe.SmoothDuality
import CombUnipotent.Theory.GoodPacket

/-! # Source separation on the smooth tower and the full count in JAMS 5.2 -/

namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting BMSZ.Construction DualPart
open BMSZ.Analysis (Kind)
open BMSZ.Howe.SmoothTower
open scoped Classical

/-- Assume irreducibility and the cycle formula at the nodes. Only the source direction
of real Howe duality is used, for the chosen normalized oscillators. -/
theorem smooth_injective (P : Choices) (r : Recursion (tower P))
    {ac : DualPart → Kind → Signs → (tower P).A → ILS.MarkedCycle}
    (hc : r.Cycles ac) {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
  Function.Injective (r.parameter h hr z) := by
  let m : BMSZ.Construction.Howe (tower P).A :=
    { det := r.det,
      negative := r.negative,
      trivial := r.trivial,
      theta := (tower P).Corresponds,
      unique := (duality P).source,
      rep := r.rep,
      step := r.graph hc,
      ac := ac,
      correct := hc.cycle }
  exact m.ordinary_injective h hr z

/-- The actual row and the determinant permutation are independent of the simultaneous
choice of normalized oscillators, also when the twist is nontrivial. -/
theorem parameter_independent (P Q : Choices) {xs : DualPart} {s : Kind} (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)
    (t : Construction.Labels xs s z) :
  (recursion P).parameter h hr z t = (recursion Q).parameter h hr z t := by
  let p := (nodeEquiv h hr z t.1).val
  let e := t.2.castLE (twists_le xs s)
  change (op P p.kind p.sign false e).perm (row P (ordinaryPaint p)) =
    (op Q p.kind p.sign false e).perm (row Q (ordinaryPaint p))
  rw [op_independent P p.kind p.sign false e Q,
    row_independent P Q (ordinaryPaint p)]
  rfl

/-- An upper bound for this finite packet suffices, including for the disconnected
orthogonal group. No equality for a connected packet is assumed. -/
theorem exhaust {xs : DualPart} {s : Kind} {z : Signs} {U : Type} [Finite U]
    (h : OrbitInput xs (root s)) (hz : Counting.Form xs s z)
    {f : Construction.Labels xs s z → U} (hi : Function.Injective f)
    (hu : Nat.card U ≤ Nat.card (Construction.Labels xs s z)) :
  Function.Bijective f ∧ Construction.count? xs s z = some (Nat.card U) := by
  have hcard : Nat.card (Construction.Labels xs s z) = Nat.card U :=
    le_antisymm (Nat.card_le_card_of_injective f hi) hu
  have hb : Function.Bijective f := BMSZ.TypeA.complete hi hcard
  have hc : Nat.card U = twists xs s * goodCount xs s z := by
    rw [← hcard]
    exact card_labels h z
  have he : good xs s = xs :=
    List.filter_eq_self.mpr (fun k hk ↦ beq_iff_eq.mpr (h.row_mod k hk))
  have hv : DualOrbit xs (root s) ∧ Counting.Form xs s z := ⟨h.dualOrbit, hz⟩
  refine ⟨hb, ?_⟩
  rw [Construction.count?, ite_eq_left hv, Construction.count, he,
    Counting.count_eq h.dualOrbit, good_only h, hc]

end BMSZ.Theory.Paper.Howe
