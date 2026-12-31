import CombUnipotent.Theory.Mixed

/-! # Full orthogonal lifting and the two branches of Construction Theorem 2.3 -/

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
variable {H R : Type} {h : DualOrbit xs (root s)} {P Q : IndexTwo}

namespace IndexTwo

abbrev system (p : P ∈ D.restrictions) := P.constituents (hClifford.out _ p)

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem full_finite (p : P ∈ D.restrictions) [Finite P.sub] : Finite P.full :=
  Finite.of_surjective _ (system p).extension_surjective

/-- Nonempty good part. No injection of the full induction map and
no assumption on the number of determinant twists of a representation. -/
theorem double (p : P ∈ D.restrictions) (q : Q ∈ D.restrictions)
    {lower : H × Q.sub → P.sub} {ind : H × Q.full → P.full} (d : Diagram h lower)
    (hc : Connected D P.sub xs s z .I)
    (hr : Connected D Q.sub (good xs s) s (reduced xs s z) .I)
    (hf : Fits xs s z) (ht : twists (good xs s) s = 2)
    (hn : Clifford.Normalizes (system p) (system q) lower)
    (sq : Clifford.Square (system p) (system q) lower ind)
    {f : Construction.Labels (good xs s) s (reduced xs s z) → Q.full}
    (hy : Realized h.good (reduced xs s z) f) :
    Function.Bijective f ∧ (∀ x, Q.det x ≠ x) ∧ (∀ x, P.det x ≠ x) ∧
      Function.Bijective ind ∧ Construction.count? xs s z = some (Nat.card P.full) := by
  have := hc.finite
  have := hr.finite
  have : Finite H := Finite.of_equiv _ d.gl.symm
  have := full_finite q
  obtain ⟨hb,hg,hp,hi,he⟩ := thm_2_3_double (d.factor hc hr) hf ht hn sq hy
  exact ⟨hb,hg,hp,hi,by rw [Construction.count?,ite_eq_left hc.valid,he]⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem sub_finite (p : P ∈ D.restrictions) (a : (system p).Oriented)
    [Finite {y // a.first y}] : Finite P.sub := by
  let f : {y // a.first y} × Bool → P.sub :=
    fun u => if u.2 then (system p).conj u.1.val else u.1.val
  apply Finite.of_surjective f
  intro y
  by_cases hy : a.first y
  · exact ⟨(⟨y,hy⟩,false),rfl⟩
  · exact ⟨(⟨_,(a.swap y).mpr hy⟩,true),(system p).conj_involutive y⟩

/-- With only bad rows in D, (9.5) runs into a single orientation.
The connected packet on the right indexes that orientation alone. -/
theorem oriented (p : P ∈ D.restrictions) {ho : DualOrbit xs (root .D)}
    (a : (system p).Oriented) {lower : H × R → {y // a.first y}} {ind : H × R → P.full}
    (d : Diagram ho lower)
    (hc : Connected D {y // a.first y} xs .D z .I)
    (hr : Connected D R (good xs .D) .D (reduced xs .D z) .I)
    (hf : Fits xs .D z) (he : ∀ x ∈ xs, x % 2 = 0)
    (hl : ∀ u, P.lies (ind u) (lower u).val) :
    (∀ x, P.det x = x) ∧ Function.Bijective ind ∧
      Construction.count? xs .D z = some (Nat.card P.full) := by
  have := hc.finite
  have := hr.finite
  have : Finite H := Finite.of_equiv _ d.gl.symm
  have := sub_finite p a
  obtain ⟨hfix,hb,hn⟩ := thm_2_3_oriented (indO := ind) hf he a (d.factor hc hr) hl
  exact ⟨hfix,hb,by rw [Construction.count?,ite_eq_left hc.valid,hn]⟩

end IndexTwo

end BMSZ.Theory
