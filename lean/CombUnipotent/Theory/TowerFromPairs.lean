import CombUnipotent.Theory.QuotientTowers

/-! # Consequences on the actual quotient tower of a pair of smooth categories -/

namespace BMSZ.Theory.Tower.FromPairs
open BMSZ BMSZ.Theory BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodTower BMSZ.Orbit
open BMSZ.Analysis (Kind)
open scoped Classical

/-- The full quotient is a member by construction of the tower. -/
theorem closed {T : Tower} {D : LocalData} (t : T.FromPairs D) :
  T.HoweCW := by
  rcases t with ⟨M, k, r, rfl⟩
  exact M.howeCW k

/-- A common target gives two nonzero joint maps. Apply source uniqueness to the
underlying pair, then separate the two source representatives. -/
theorem source {T : Tower} {D : LocalData} (t : T.FromPairs D)
    (hh : ∀ P ∈ D.howePairs, P.Howe) :
  T.SourceUnique := by
  rcases t with ⟨M, k, r, rfl⟩
  intro s z w x u y h g
  obtain ⟨i, hi⟩ := (hh _ (r.pairs s z w h.1)).source (Models.Registered.related k h) (Models.Registered.related k g)
  exact (M.atlas s.dual w).separate x h.2.1.1 u g.2.1.1 ⟨matchOfEquiv i hi⟩

/-- Transport the series of the original object to the identical tower representative. -/
theorem series {T : Tower} {D : LocalData} (t : T.FromPairs D)
    (hf : ∀ C ∈ D.smoothCategories, C.FiniteLength) :
  ∀ (s : Kind) (z : Signs) (x : T.A), x ∈ T.cw s z →
        UnitaryLift.Series (T.rep s z) (T.cw s z) x := by
  rcases t with ⟨M, k, r, rfl⟩
  intro s z x hx
  exact BMSZ.Theory.GoodCoinvariant.series (M.atlas s z)
    (hf _ (r.categories s z)) x hx

end BMSZ.Theory.Tower.FromPairs
