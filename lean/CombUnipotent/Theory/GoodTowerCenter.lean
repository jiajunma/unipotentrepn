import CombUnipotent.Theory.GoodTowerClasses

/-! # The good-parity construction over the invariant central character -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {L : Stages} {b : Coordinates C L}
  {d : Components C A} {S : Stage} {s : Kind} {z : Signs} {u : Position C S s z}
  {P : Central.Parameters D S} {H : Type} [Group H] {B : P.F.Action H}
  {K : TwoSidedIdeal S.R}

omit hCharacterAction hPrimitive hRegularCharacters hFamilyOrder hGeometricCut in
theorem parabolic {xs : DualPart} (o : OrbitInput xs (root s))
    (f : Full D (C.Unip xs s z) xs s z) : ParabolicInput D C f.valid.1 z where
  outside h := False.elim (h (by simp [Fits,nb,bad_nil o]))
  pure _ _ := f
  mixed _ h := False.elim (h o)

omit hClifford hCharacterAction hPrimitive hRegularCharacters hFamilyOrder hGeometricCut in
/-- Pure parameters admit no mixed or missing-signature alternative.
Thus the central comparison uses only the one current enumeration. -/
theorem ideal (f : Full D (C.Unip S.rows s z) S.rows s z)
    (q : P.Chart B u) (j : P.Action) (hK : Maximal (B.Admissible P.χ) K) :
    FullIdeal D u K :=
  q.full j f.valid.1 (by
    intro hs
    subst s
    simpa [Full,twists] using f) hK

namespace Families
variable (a : SmoothCategory A C) (m : Families D W b (a.continuous_neg d))
  (hc : C.models ⊆ D.cycleStages) (ht : T.FromPairs) (h₀ : W.ZeroSpace C)
  (o : OrbitInput S.rows (root s)) (f : Full D (C.Unip S.rows s z) S.rows s z)
  (q : P.Chart B u) (j : P.Action) (hK : Maximal (B.Admissible P.χ) K)

include f q j hK in
/-- Theorem 3.16, the cycle assertion and Theorem 2.1 on the actions
satisfying (2.2). The class map retains the actual label of every row. -/
theorem over_center :
    ∃ e : Labels S.rows s z ≃ Paper.Classes (Paper.Special u (A s z).cw K),
      (∀ t, let r := (m.lift a hc ht h₀ o z t).val
            C.ac S.rows s z r = GoodPacket.prediction o z t ∧
              ∃ h : Paper.Special u (A s z).cw K (T.rep s z r),
                e t = Quotient.mk (Paper.iso _) ⟨T.rep s z r,h⟩) ∧
      Construction.count? S.rows s z =
        some (Nat.card (Paper.Classes (Paper.Special u (A s z).cw K))) ∧
      ∀ X, Paper.Special u (A s z).cw K X → UnitaryLift.Unitarizable X := by
  have k := ideal f q j hK
  obtain ⟨he,hn,hu⟩ := m.actual a hc ht h₀ o k f
  refine ⟨Equiv.ofBijective _ he, fun t ↦ ?_,hn,hu⟩
  obtain ⟨w,h⟩ := m.entry a hc ht h₀ o k t
  exact ⟨w.cycle,h⟩

end Families

end BMSZ.Theory.GoodTower
