import CombUnipotent.LocalData
import CombUnipotent.Theory.Parameters

/-! # Connected and full packets from the local hypotheses -/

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

/-- An identification with a specified packet, carrying its exact
partition, real form, and orientation. -/
def Connected (D : LocalData) (U : Type) (xs : DualPart) (s : Kind) (z : Signs)
    (i : Branch) : Prop :=
  ∃ P ∈ D.packets, Nonempty (U ≃ P.U) ∧
    P.xs = xs ∧ P.s = s ∧ P.z = z ∧ P.i = i

namespace Connected

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem finite (h : Connected D U xs s z i) : Finite U := by
  obtain ⟨P,_,⟨e⟩,_⟩ := h
  exact Finite.of_equiv _ e.symm

omit hClifford in
theorem count (h : Connected D U xs s z i) :
    Nat.card U = Counting.count xs s z i := by
  obtain ⟨P,hP,⟨e⟩,rfl,rfl,rfl,rfl⟩ := h
  exact (Nat.card_congr e).trans (Packet.count_eq (hRegularCharacters.out _ hP)
    (hFamilyOrder.out _ hP) (hGeometricCut.out _ hP))

omit hClifford in
theorem paths (h : Connected D U xs s z i) (ho : DualOrbit xs (root s)) :
    Nat.card U = Nat.card (Pieri.Indices ho z i) :=
  h.count.trans (Pieri.card_indices ho z i).symm

omit hClifford in
theorem residual (h : Connected D U xs s z i) (hg : OrbitInput xs (root s)) :
    Multiplicity U xs s z := by
  obtain ⟨P,hP,⟨e⟩,rfl,rfl,rfl,rfl⟩ := h
  rw [Multiplicity,Nat.card_congr e,Packet.count_eq (hRegularCharacters.out _ hP)
    (hFamilyOrder.out _ hP) (hGeometricCut.out _ hP),Counting.count_eq P.orbit,
    good_only hg,← card_family hg]
  exact Nat.card_congr (Pieri.goodEquiv hg _)

omit hClifford in
theorem empty (h : Connected D U xs s z i) (ho : DualOrbit xs (root s))
    (hn : ¬Relevant xs s z i) : IsEmpty U := by
  have := h.finite
  exact thm_2_20_empty ho hn (h.count.trans (Counting.count_spec ho z i))

end Connected

/-- On the full orthogonal side use the scoped index-two relation.
No condition of freeness is imposed on the determinant. -/
def Full (D : LocalData) (U : Type) (xs : DualPart) (s : Kind) (z : Signs) : Prop :=
  if twists xs s = 1 then Connected D U xs s z .I else
    ∃ P ∈ D.restrictions, Nonempty (U ≃ P.full) ∧ Connected D P.sub xs s z .I

namespace IndexTwo
variable {P : IndexTwo}

def reindex (h : P.CliffordTheory) (e : U ≃ P.full) :
    Clifford U P.sub where
  lies x y := P.lies (e x) y
  det x := e.symm (P.det (e x))
  conj := P.conj
  below x := h.below (e x)
  above y := by
    obtain ⟨x,hx⟩ := h.above y
    exact ⟨e.symm x,by simpa using hx⟩
  restriction hxy z := h.restriction hxy z
  induction {x y} hxy w := by
    rw [h.induction hxy (e w),e.injective.eq_iff,Equiv.eq_symm_apply]
  split {x y} hxy := by
    rw [Equiv.symm_apply_eq,h.split hxy]

end IndexTwo

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem Full.finite (a : Full D U xs s z) : Finite U := by
  unfold Full at a
  split at a
  · exact a.finite
  · obtain ⟨P,hP,⟨e⟩,hc⟩ := a
    have := hc.finite
    exact Finite.of_surjective _ (IndexTwo.reindex (hClifford.out _ hP) e).extension_surjective

theorem Full.upper (a : Full D U xs s z) (h : OrbitInput xs (root s)) :
    UpperInput U xs s z := by
  unfold UpperInput
  unfold Full at a
  split at a
  · next ht => rw [ite_eq_left ht]; exact a.residual h
  · next ht =>
    obtain ⟨P,hP,⟨e⟩,hc⟩ := a
    rw [ite_eq_right ht]
    exact ⟨P.sub,hc.finite,⟨IndexTwo.reindex (hClifford.out _ hP) e⟩,hc.residual h⟩

end BMSZ.Theory
