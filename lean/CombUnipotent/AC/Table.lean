import CombUnipotent.AC.LiftMap
import CombUnipotent.AC.Locate
import CombUnipotent.AC.Reading

/-! # The table formula, including mixed central characters -/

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

variable [Module.Finite (Poly V) M]

theorem row (d : Compatible s v) (hr : Rational s (compactOp d))
    (j : (orbitRanks P xs).points) :
    ∑ i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points,
      piece hs ht c (generator d hr i).regular j = reading m c d j := by
  by_cases hz : (points P Q xs β ((orbitRanks P xs).matrix j)).Nonempty
  · obtain ⟨i,f,u,hf,h,hy,hu⟩ := locate s t c hz.choose_spec
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact (reading_at hs ht m c d hr hz hf h hy).symm
    intro l _ hl
    have he : ¬ (incident P Q (generator d hr l).base j).Nonempty :=
      fun h ↦ hl (hu l h)
    rw [piece,dite_eq_right he]
  unfold reading OrbitFibre.Polarized.geometric
  rw [dite_eq_right hz]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have he : ¬ (incident P Q (generator d hr l).base j).Nonempty := by
    rintro ⟨f,hf⟩
    obtain ⟨z,hz',_⟩ := in_chart (i := l) c hf
    exact hz ⟨z,hz'⟩
  rw [piece,dite_eq_right he]

variable {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}

include hs ht in
/-- The formula already holds on the sum of the ordinary fibres. The
annihilation hypothesis is only needed to use that sum as a reduced cycle. -/
theorem on_fibres (hL : OnGenerators L) (d : Compatible s v)
    (hr : Rational s (compactOp d)) :
    L (reducedClass d (DualPart.momentDescent xs (finrank ℂ V))) = (table t xs).lift m c d := by
  rw [reduced_eq d hr,map_sum,lift_eq_sum]
  simp_rw [on_bundle hs ht c hL,total]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ ↦ row hs ht m c d hr j)

variable (Z : Model s t α β b)

include hs ht in
theorem reduced (hL : OnGenerators L) : ReducedFormula Z c L := by
  intro X _ _ _ _ _ v d hr _
  exact on_fibres hs ht Z.actions c hL d hr

end BMSZ.AC.Joint
