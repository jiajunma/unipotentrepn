import CombUnipotent.Homogeneous.DeterminantDatum

/-! # Markings of twists by either determinant on an orthogonal space -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open Orbit.MYD _root_.ILS Characters Graded.Levi

variable {x : Module.End ℂ V} (hd : C.d = 1) (he : C.ε = 1)
  (p q : ℕ)

variable (hc : Correction s η)
open _root_.ACResult

include hd

theorem twistDatum_pattern (e : Cycle.Datum s x)
    (T : RowTests s x) (hx : x ∈ C.p) (hn : IsNilpotent x)
    {E F : ILS} (r : Reading s x E η e.action) (u : Reading s x F η (twistDatum hd p q e).action) :
    pattern T F = shift T p q (pattern T E) := by
  funext i
  apply bit_inj
  have h : bit (shift T p q (pattern T E) i) =
      (-1:ℂ)^parity p q i * bit (pattern T E i) := alter_bit _ _
  rw [h]
  apply mul_left_cancel₀ (char_nonzero η (T.lift i))
  rw [← (twistDatum hd p q e).test u T i,twistDatum_action hd p q e (T.probe i).toCentral,
    on_test T hx hn i p q,e.test r T i,mul_assoc,mul_comm (bit _)]

include he in
theorem twistDatum_label (hx : x ∈ C.p) (hn : IsNilpotent x) (e : Cycle.Datum s x) :
    Finsupp.single (Cycle.Datum.label hb hx hn hc (twistDatum hd p q e)) (1 : ℤ) =
      linearTwist ((-1)^p) ((-1)^q) (Finsupp.single (Cycle.Datum.label hb hx hn hc e) 1) := by
  obtain ⟨E,⟨r⟩,hE,hT,hl⟩ := Cycle.Datum.spec hb hx hn hc e
  obtain ⟨F,⟨u⟩,hF,hU,hl'⟩ := Cycle.Datum.spec hb hx hn hc (twistDatum hd p q e)
  obtain ⟨T⟩ := row_tests s hx hn
  rw [← hl,← hl',← diagram_pattern T hb hE hF hU,
    twistDatum_pattern hd p q e T hx hn r u,diagram_shift T hd he hE,
    ← diagram_pattern T hb hE hE hT]
  exact (twist_generator _ _ _).symm

end BMSZ.Homogeneous
