import CombUnipotent.Theory.ReductionWeight
import CombUnipotent.Theory.ReductionWall

/-! # The three induction identities on characters imply Theorem 2.3 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {L : A.Linear} {z : Signs} {U V R S : Type}
open PacketWeight
open scoped TensorProduct

/-- The individual irreducible coefficients of a wall evaluation. -/
def ReductionWall.Coordinates {m : BadModel D h L} (b : ReductionWall m V U)
    (w : L.model.U × V → U →₀ ℕ) : Prop :=
  ∀ x y u, b.model.t.irr.repr
    (b.model.wall (b.model.b.irr (b.left x) ⊗ₜ[ℂ] b.model.g.irr (b.right y)))
      (b.view u) = (w (x,y) u : ℂ)

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies
  hACartans hVogan in
theorem ReductionWall.Coordinates.value {m : BadModel D h L} {b : ReductionWall m V U}
    {w : L.model.U × V → U →₀ ℕ} (e : b.Coordinates w) (a : L.model.U × V) :
    w a = atom (b.lower a) := by
  obtain ⟨x,y⟩ := a
  ext u
  have E := e x y u
  rw [b.lower_class,Module.Basis.repr_self,Finsupp.single_apply,b.view.injective.eq_iff] at E
  rw [atom,Finsupp.single_apply]
  split at E <;> simp_all <;> exact_mod_cast E.symm

/-- Three character identities. In the last case only coefficients
in the selected orientation enter the hypothesis. -/
inductive ReductionIdentity (m : BadModel D h L) (z : Signs)
    (w : L.model.U × V → U →₀ ℕ) : Prop where
  | single (ht : twists (good xs s) s = 1) (hc : Connected D U xs s z .I)
      (hr : Connected D V (good xs s) s (reduced xs s z) .I)
      (b : ReductionWall m V U) (law : b.Coordinates w)
  | double (ht : twists (good xs s) s = 2) (p : Sheet D U) (q : Sheet D V)
      (hc : Connected D p.sub xs s z .I)
      (hr : Connected D q.sub (good xs s) s (reduced xs s z) .I)
      (b : ReductionWall m q.sub p.sub)
      (hn : Clifford.Normalizes p.system q.system b.lower)
      (law : Compatibility p.system q.system b.lower w)
  | oriented (ht : TwoOrbits xs s) (p : Sheet D U) (d : p.system.Oriented)
      (hc : Connected D {y // d.first y} xs s z .I)
      (hr : Connected D V (good xs s) s (reduced xs s z) .I)
      (b : ReductionWall m V {y // d.first y})
      (law : ∀ a (z : {y // d.first y}),
        restrict p.system (w a) z.val = if z = b.lower a then 1 else 0)

namespace ReductionIdentity
variable {m : BadModel D h L} {w : L.model.U × V → U →₀ ℕ}
    (e : ReductionIdentity m z w)
include e

omit hRegularCharacters hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans
  hVogan in
theorem residual : Full D V (good xs s) s (reduced xs s z) := by
  cases e with
  | single ht _ hr _ _ => rwa [Full,ite_eq_left ht]
  | double ht p q hc hr b hn law =>
    rw [Full,ite_eq_right (by omega)]
    exact ⟨q.model,q.member,⟨q.identify⟩,hr⟩
  | oriented ht p d hc hr b law =>
    rwa [Full,ite_eq_left (twoOrbits_iff.mp ht).2]

theorem induction (hf : Fits xs s z)
    {f : Labels (good xs s) s (reduced xs s z) → V}
    (hy : Realized h.good (reduced xs s z) f) :
    ∃ ind : L.model.U × V → U, (∀ a, w a = atom (ind a)) ∧ Function.Bijective ind ∧
      Construction.count? xs s z = some (Nat.card U) := by
  have hv := e.residual
  have hp := hv.exhaust h.good hy
  cases e with
  | single ht hc hr b law =>
    exact ⟨b.lower,law.value,b.diagram.single hc hr hf ht⟩
  | double ht p q hc hr b hn law =>
    have := hr.finite
    have := hv.finite
    have hcard : Nat.card V = 2 * Nat.card q.sub := by
      rw [← Nat.card_eq_of_bijective _ hp.1,card_labels (dp := good xs s) h.good,ht,
        (hr.residual h.good).card h.good]
      rfl
    obtain ⟨ind,he,sq⟩ := law.lift (q.system.saturated.mp hcard)
    have hi := Clifford.thm_2_3_good (b.bijective hc hr hf) hn hcard sq
    refine ⟨ind,he,hi,?_⟩
    rw [Construction.count?,ite_eq_left hc.valid,packet_size h hf hi (Nat.card_congr m.gl)
      (Nat.card_eq_of_bijective _ hp.1).symm]
  | oriented ht p d hc hr b law =>
    let ind := d.packetEquiv ∘ b.lower
    have hi : Function.Bijective ind := d.packetEquiv.bijective.comp (b.bijective hc hr hf)
    refine ⟨ind,fun a ↦ PacketWeight.oriented d _ (law a),hi,?_⟩
    rw [Construction.count?,ite_eq_left hc.valid,packet_size h hf hi (Nat.card_congr m.gl)
      (Nat.card_eq_of_bijective _ hp.1).symm]

end ReductionIdentity

end BMSZ.Theory
