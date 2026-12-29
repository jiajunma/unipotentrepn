import CombUnipotent.AC.DeckReduction
import CombUnipotent.AC.Geometric

/-! # JAMS Proposition 8.12 on both sheets of the source cover -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
variable
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

variable (hs : ClassicalCover s) (ht : ClassicalCover t)
  (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β) (hL : OnGenerators L)
  [Module.Finite (Poly V) M]

include hs ht m c hL

/-- The classical fibre calculation after the covering character has
been matched. The equality here still reads the full stabilizer groups. -/
theorem matched_lift (ha : d.Algebraic) (hi : input Q xs ≤ Module.annihilator (Poly V) M) :
    let E := Mixed.classes (dualCover t) xs
    E.valid (b.action v) ∧ E.value (b.action v) =
      L (reducedClass d (DualPart.momentDescent xs (finrank ℂ V))) := by
  obtain ⟨hv,he⟩ := Polarized.proposition_8_12 m c ha (table_formula t xs) hi
  obtain ⟨hw,h⟩ := Mixed.matching (m.target_algebraic (c := c) v) hv
  exact ⟨hw,h.trans (he.trans
    (Joint.on_fibres hs ht m c hL d (Joint.rational_of_algebraic ha)).symm)⟩

/-- On a double cover project to the quotient by the twisted deck
differences. This changes neither the lifted module nor the image of
the ordinary source fibres. -/
theorem lift_reduced (d : Compatible s v) (hr : Rational s (compactOp d))
    (hi : input Q xs ≤ Module.annihilator (Poly V) M) :
    let E := Mixed.classes (dualCover t) xs
    E.valid (b.action v) ∧ E.value (b.action v) =
      L (reducedClass d (DualPart.momentDescent xs (finrank ℂ V))) := by
  rcases hs.sheets with ⟨p,hp⟩ | ⟨g,hg,hv,h2,hc⟩
  · exact matched_lift hs ht m c hL (linear_regular d hr p hp) hi
  have := (Mixed.onSlice_of_reduced hi).noetherian
  let h := opposite_stable d hc
  have ha := matched_regular d hr hg hv hc
  have hi' := hi.trans (annihilator_surj (opposite d g).mkQ (opposite d g).mkQ_surjective)
  obtain ⟨hq,he⟩ := matched_lift hs ht m c hL ha hi'
  obtain ⟨e,heq,_⟩ := deck_equiv m (LinearMap.ker_eq_bot.mp c.injective) d hg hc
  have hf (k) (z) : e.symm (b.action h.modulo k z) = b.action v k (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply,heq,e.apply_symm_apply]
  obtain ⟨hw,he'⟩ := Mixed.value_equiv hq e.symm hf
  exact ⟨hw,he'.symm.trans (he.trans (deck_class hs ht c hL d hr hi hg h2 hc).symm)⟩

/-- The reduced identity has no matching or semisimplicity assumption. -/
theorem proposition_8_12 (d : Compatible s v) (hr : Rational s (compactOp d))
    (hi : input Q xs ≤ Module.annihilator (Poly V) M) :
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    D.valid v ∧ E.valid (b.action v) ∧ E.value (b.action v) = L (D.value v) := by
  have hd := Mixed.reduced_valid d hr hi
  obtain ⟨he,h⟩ := lift_reduced hs ht m c hL d hr hi
  exact ⟨hd,he,h.trans (congrArg L (Mixed.thin d hd hi).symm)⟩

end BMSZ.AC.Commutative
