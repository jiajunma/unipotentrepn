import CombUnipotent.Theory.InducedUnitaryModulus
import CombUnipotent.Analysis.OpenCellCompactIwasawaChange

/-! # Deriving the compact integral in normalized induction from the group factorization -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory
open scoped Classical

open Analysis.OpenCell.Compact WavefrontRow.Incidence.Germs
open scoped NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {P K : Subgroup G}

variable [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (hp : IsClosed (P : Set G)) (cover : ∀ g : G, ∃ a : P, ∃ k : K, a.val*k.val = g)
    (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include cover dg in
theorem haar_exists :
    letI : LocallyCompactSpace P := hp.locallyCompactSpace
    ∃ D : Decomposition P dk, ∀ a, D.δ a = (Measure.modularCharacter a : ℝ) := by
  let : LocallyCompactSpace P := hp.locallyCompactSpace
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set G))
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  let : T2Space (G ⧸ P) := Iwasawa.hausdorff hp
  let : MeasurableSpace (G ⧸ P) := borel _
  let : BorelSpace (G ⧸ P) := ⟨rfl⟩
  have h (g : G) : ∃ a : P, ∃ k : K, g = a.val * K.subtype k := by
    obtain ⟨a,k,rfl⟩ := cover g
    exact ⟨a,k,rfl⟩
  obtain ⟨δ,H,hm⟩ := haar_flag hp continuous_subtypeVal h (Measure.haar (G := P))
  have R := H.model hm dk dg
  exact ⟨Transversal.decompose R,fun a ↦ congrArg NNReal.toReal (modulus_eq hm a)⟩

def ofHaar : Decomposition P dk := (haar_exists hp cover dk dg).choose

theorem ofHaar_modulus (a : P) :
    letI : LocallyCompactSpace P := hp.locallyCompactSpace
    (ofHaar hp cover dk dg).δ a = (Measure.modularCharacter a : ℝ) :=
  (haar_exists hp cover dk dg).choose_spec a

end BMSZ.Theory.InducedUnitary
