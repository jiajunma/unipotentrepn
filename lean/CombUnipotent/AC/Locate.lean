import CombUnipotent.AC.Summand

/-! # The unique source orbit contributing at a nonempty target fibre -/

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
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V}

/-- Start with the very point used to read the orbit table. Transport
its source moment to the unique representative without changing its target. -/
theorem locate (s : Cover G Q) (t : Cover H P) (c : Polarized P Q xs α β)
    {z : ι → ℂ} (hz : z ∈ points P Q xs β ((orbitRanks P xs).matrix j)) :
    ∃ (i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points)
      (f : W →ₗ[ℂ] V) (u : G), f ∈ incident P Q i j ∧ Sends s t (β z) f u 1 ∧
      (s.rep u).conj (P.momentRight Q (β z)) =
        (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).matrix i ∧
      ∀ i' : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points,
        (incident P Q i' j).Nonempty → i' = i := by
  obtain ⟨i,⟨a,ha,he⟩,hu⟩ :=
    orbitRanks_unique (P.momentRight_mem_p Q c.dual _ (c.polarized z)) hz.2
  obtain ⟨g,rfl⟩ := s.onto a ha
  let y := howeAction (1,s.rep g) (β z)
  have hp : y ∈ P.polarization Q :=
    (P.howeAction_mem_polarization_iff Q P.complexK.one_mem ha _).mpr (c.polarized z)
  have hL : P.momentLeft Q y = (orbitRanks P xs).matrix j :=
    (P.momentLeft_howeAction Q P.isometryGroup.one_mem ha.1 _).trans hz.1
  have hR : P.momentRight Q y = (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).matrix i :=
    (P.momentRight_howeAction Q P.isometryGroup.one_mem ha.1 _).trans he
  refine ⟨i,y,g,⟨hp,hL,hR⟩,?_,he,?_⟩
  · intro v
    rw [map_one]
    rfl
  rintro l ⟨w,hw⟩
  obtain ⟨z',hz',rfl⟩ := in_chart c hw
  obtain ⟨g',hg'⟩ := c.one_orbit s ((orbitRanks P xs).column j j.prop) hz hz'
  refine hu l ⟨s.rep g',s.compact g',?_⟩
  rw [← P.momentRight_howeAction Q P.isometryGroup.one_mem (s.compact g').1,hg',hw.2.2]

end BMSZ.AC.Joint
