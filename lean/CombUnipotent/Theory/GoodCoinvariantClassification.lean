import CombUnipotent.Theory.QuotientTowers
import CombUnipotent.Theory.GoodTowerCenter

/-! # The good-parity map constructed using actual Howe inputs -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

namespace Models.Registered

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} (r : M.Registered)
  {C : Charts (M.tower r.stable)} {L : Stages} {b : Coordinates C L}
  {d : Components C (M.representatives r.stable)}
  (a : SmoothCategory (M.representatives r.stable) C)
  (m : Families D (M.tensors r.stable) b (a.continuous_neg d))
  (hc : C.models ⊆ D.cycleStages) (h₀ : (M.tensors r.stable).ZeroSpace C)
  {S : Stage} {s : Kind} {z : Signs} {u : Position C S s z}
  {P : Central.Parameters D S} {H : Type} [Group H] {B : P.F.Action H}
  {K : TwoSidedIdeal S.R} (o : OrbitInput S.rows (root s))
  (f : Full D (C.Unip S.rows s z) S.rows s z)
  (q : P.Chart B u) (j : P.Action) (hK : Maximal (B.Admissible P.χ) K)

def label (t : Labels S.rows s z) : M.A :=
  (m.lift a hc (r.tower r.stable) h₀ o z t).val

include f q j hK in
/-- The quotient in (2.2) uses continuous equivariant isomorphism of
the actual smooth actions. The representation at each label is computed
with the full Hausdorff quotient of the fixed oscillator tensor. -/
theorem classification :
    ∃ e : Labels S.rows s z ≃ Paper.Classes (Paper.Special u (M.atlas s z).cw K),
      (∀ t, let y := r.label a m hc h₀ o t
            C.ac S.rows s z y = GoodPacket.prediction o z t ∧
              ∃ h : Paper.Special u (M.atlas s z).cw K (M.rep s z y),
                e t = Quotient.mk (Paper.iso _) ⟨M.rep s z y,h⟩) ∧
      Construction.count? S.rows s z =
        some (Nat.card (Paper.Classes (Paper.Special u (M.atlas s z).cw K))) ∧
      ∀ X, Paper.Special u (M.atlas s z).cw K X → UnitaryLift.Unitarizable X := by
  have k := GoodTower.ideal f q j hK
  obtain ⟨he,hn,hu⟩ := m.actual a hc (r.tower r.stable) h₀ o k f
  refine ⟨Equiv.ofBijective _ he, fun t ↦ ?_,hn,hu⟩
  obtain ⟨w,h⟩ := m.entry a hc (r.tower r.stable) h₀ o k t
  exact ⟨w.cycle,h⟩

end Models.Registered

end BMSZ.Theory.GoodCoinvariant
