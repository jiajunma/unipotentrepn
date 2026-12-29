import CombUnipotent.Theory.QuotientTowers

/-! # Consequences on the actual quotient tower of a pair of smooth categories -/

namespace BMSZ.Theory.Tower.FromPairs
open BMSZ BMSZ.Theory BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodTower BMSZ.Orbit
open BMSZ.Analysis (Kind)
open scoped Classical

/-- The full quotient is a member by construction of the tower. -/
theorem closed {T : Tower} (t : T.FromPairs) :
  T.HoweCW := by
  rcases t with ⟨M, k, r, rfl⟩
  exact M.howeCW k

/-- A common target gives two nonzero joint maps. Apply source uniqueness to the
underlying pair, then separate the two source representatives. -/
theorem source {T : Tower} (t : T.FromPairs) : T.SourceUnique := by
  rcases t with ⟨M, k, r, rfl⟩
  intro s z w x u y h g
  obtain ⟨i, hi⟩ := (r.pairs s z w h.1).duality.source
    (Models.Registered.related k h) (Models.Registered.related k g)
  exact (M.atlas s.dual w).separate x h.2.1.1 u g.2.1.1 ⟨matchOfEquiv i hi⟩

/-- Use the series of the same representative at the given signature of the quotient tower. -/
theorem series {T : Tower} (t : T.FromPairs) (s : Kind) (z : Signs)
    (v : GoodParameter.Parameter.Valid s z) (x : T.A) (hx : x ∈ T.cw s z) :
  UnitaryLift.Series (T.rep s z) (T.cw s z) x := by
  obtain ⟨M, k, r, rfl⟩ := t
  exact r.finite s z v x hx

end BMSZ.Theory.Tower.FromPairs
