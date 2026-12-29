import CombUnipotent.AC.FibrePartner
import CombUnipotent.AC.Relations

/-! # Reading an actual orbit-table summand in the stabilizer presentation -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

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
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V} {u : G} {z : ι → ℂ}

variable (hs : ClassicalCover s) (ht : ClassicalCover t)
  (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)

/-- Use the original vacuum in the partner formula and the coordinates
of the dual cover in the stabilizer group. -/
def reading (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (d : Compatible s v) (j : (orbitRanks P xs).points) :
    KGroup (dualCover t) xs :=
  geometric m c d ((orbitRanks P xs).column j j.prop)
    (i := fun k : At (dualCover t) j ↦ k.val) (fun k ↦ fixes (s := dualCover t) k)
    (Stabilizer.classOf (Stabilizer.groupAt (dualCover t) (orbitRanks P xs))
      (Stabilizer.coordinates (dualCover t)) j)

theorem lift_eq_sum (d : Compatible s v) :
    (table t xs).lift m c d = ∑ j, reading m c d j := by
  rw [OrbitTable.lift]
  exact Fintype.sum_equiv (Indexed.enum (orbitRanks P xs)) _ _ (fun _ ↦ rfl)

/-- The comparison holds at the chart point actually chosen by the
table. No algebraicity on the matching sheet is needed. -/
theorem read_move (d : Compatible s v) {A : Generator s (DualPart.momentDescent xs (finrank ℂ V))}
    (hz : z ∈ points P Q xs β ((orbitRanks P xs).matrix j))
    (hf : f ∈ incident P Q A.base j) (h : Sends s t (β z) f u 1)
    {e : Fibre M (P.momentRight Q (β z)) ≃ₗ[ℂ] A.space}
    (he : FibreMove v A u (P.momentRight Q (β z)) e) :
    Stabilizer.read (Stabilizer.groupAt (dualCover t) (orbitRanks P xs))
      (Stabilizer.coordinates (dualCover t)) j
      (fun k x ↦ (matched m c d ((orbitRanks P xs).column j j.prop) hz
        (i := fun k : At (dualCover t) j ↦ k.val)
        (fun k ↦ fixes (s := dualCover t) k) k).descended x) =
      piece hs ht c A.regular j := by
  let hp := partners s t c hf
  obtain ⟨E,hE⟩ := relation_equiv d h hf he
  rw [universal hs ht hf hp (piece_is_summand hs ht c A j),value]
  refine Eq.trans ?_ (Stabilizer.read_action (action_regular hs ht hf hp A.regular))
  apply Stabilizer.read_equiv _ E
  intro k x
  have ha := (c.partner_exists s ((orbitRanks P xs).column j j.prop) hz
    (fixes (s := dualCover t) k)).choose_spec
  exact over_equivariant d h hf hp he hE k ha (m.partner c d ha).descended (fun _ ↦ rfl) x

theorem reading_at [Module.Finite (Poly V) M] (d : Compatible s v)
    (hr : Rational s (compactOp d))
    (hz : (points P Q xs β ((orbitRanks P xs).matrix j)).Nonempty)
    (hf : f ∈ incident P Q i j) (h : Sends s t (β hz.choose) f u 1)
    (hy : (s.rep u).conj (P.momentRight Q (β hz.choose)) =
      (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).matrix i) :
    reading m c d j = piece hs ht c (generator d hr i).regular j := by
  obtain ⟨e,he⟩ := coordinate_move d hr hy
  unfold reading OrbitFibre.Polarized.geometric
  rw [dite_eq_left hz]
  exact read_move hs ht m c d (A := generator d hr i) hz.choose_spec hf h he

end BMSZ.AC.Joint
