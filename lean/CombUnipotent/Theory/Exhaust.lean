import CombUnipotent.Theory.Scoped

/-! # Exhaustion for Construction (3.16) with a scoped connected packet -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Construction
open scoped Classical

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  {xs : DualPart} {s : Kind} {z : Signs} {i : Branch} {U : Type}

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem Connected.valid (hc : Connected D U xs s z i) :
    DualOrbit xs (root s) ∧ Form xs s z := by
  obtain ⟨P,_,_,rfl,rfl,rfl,rfl⟩ := hc
  exact ⟨P.orbit,P.form⟩

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem Full.valid (a : Full D U xs s z) : DualOrbit xs (root s) ∧ Form xs s z := by
  unfold Full at a
  split at a
  · exact a.valid
  · obtain ⟨_,_,_,hc⟩ := a
    exact hc.valid

theorem Full.exhaust (a : Full D U xs s z) (h : OrbitInput xs (root s))
    {f : Construction.Labels xs s z → U} (hr : Realized h z f) :
    Function.Bijective f ∧ Construction.count? xs s z = some (Nat.card U) := by
  have := a.finite
  obtain ⟨hb,hc⟩ := thm_3_16_b h (a.upper h) hr
  have he : good xs s = xs := List.filter_eq_self.mpr
    (fun k hk ↦ beq_iff_eq.mpr (h.row_mod k hk))
  refine ⟨hb,?_⟩
  rw [Construction.count?,ite_eq_left a.valid,Construction.count,he,Counting.count_eq
    a.valid.1,good_only h,hc]

namespace Recursion
variable {T : Tower} (r : Recursion T)
  {ac : DualPart → Kind → Signs → T.A → ILS.MarkedCycle}

/-- The only inputs about the lift itself are irreducibility, the
cycle formula and the given factorization through the target packet. -/
theorem exhaust (hs : T.SourceUnique) (hc : r.Cycles ac)
    (a : Full D U xs s z) (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (f : Construction.Labels xs s z → U) (incl : U → T.A)
    (hi : ∀ t, incl (f t) = r.parameter h hr z t) :
    Function.Bijective f ∧ Construction.count? xs s z = some (Nat.card U) :=
  a.exhaust h (Or.inl ⟨hr,T.A,r.comparison hs hc,incl,hi⟩)

end Recursion

theorem Full.quaternionic (a : Full D U xs s z) (h : OrbitInput xs (root s))
    (hq : quaternionic s) (f : Construction.Labels xs s z → U) (ac : U → SYD.Cycle)
    (hc : ∀ t, ac (f t) = (starEquiv h hq z t).val) :
    Function.Bijective f ∧ Construction.count? xs s z = some (Nat.card U) ∧
      Function.Injective ac ∧ Set.range ac = Quaternionic.Fibre s (bvCols xs (root s)) z := by
  have := a.finite
  have hp := a.exhaust h (f := f) (Or.inr ⟨hq,ac,hc⟩)
  exact ⟨hp.1,hp.2,thm_5_3_star h hq (a.upper h) f ac hc⟩

/-- The determinant acts freely when the two twists are present. -/
theorem IndexTwo.free {P : IndexTwo} (hP : P ∈ D.restrictions)
    (hs : Connected D P.sub xs s z .I) (h : OrbitInput xs (root s))
    (ht : twists xs s = 2) {f : Construction.Labels xs s z → P.full}
    (hr : Realized h z f) :
    (∀ x, P.det x ≠ x) ∧ (∀ y, P.conj y = y) := by
  let c := P.constituents (hClifford.out _ hP)
  have hi : Full D P.full xs s z := by
    rw [Full,ite_eq_right (by omega)]
    exact ⟨P,hP,⟨Equiv.refl _⟩,hs⟩
  have := hi.finite
  have := hs.finite
  have h2 : Nat.card P.full = 2 * Nat.card P.sub := by
    rw [(thm_3_16_b h (hi.upper h) hr).2,ht,(hs.residual h).card h]
  have he := c.saturated.mp h2
  exact ⟨he,c.free_iff.mp he⟩

end BMSZ.Theory
