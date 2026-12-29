import CombUnipotent.AC.Table

/-! # The positive geometric map and its application to a lifted filtration -/

noncomputable section
namespace BMSZ.AC
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V} {u : G} {z : ι → ℂ}

variable (Z : Model s t α β b)

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)] in
/-- JAMS §§4 and 8. The same positive homomorphism works on every
source module and all the layers of every thickening. -/
theorem Model.geometric_map : GeometricMap Z xs := by
  intro hs ht _ h hx
  let c := Z.polar h hx
  obtain ⟨L,⟨hl,hL⟩,_⟩ := Joint.positive_map hs ht c Z.actions
  have hR := Joint.reduced hs ht c Z hL
  refine ⟨L,hl,hL,hR,?_⟩
  intro X _ _ _ _ _ u d hr m _
  exact hR.layers hr m

variable {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}

theorem Model.geometric_upper (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) (hL : OnGenerators L)
    {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X) (hk : Matched s M.K)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {m : ℕ} (hm : power F.Gr (input Q xs) m = ⊥) :
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    let E := classes (dualCover t) xs
    ∃ hT : Good B.layers (Z.K M), E.valid hT.graded ∧
      E.value hT.graded ≤
        L ((classes s (DualPart.momentDescent xs (finrank ℂ V))).value hF.graded) :=
  Z.upper_via (Joint.reduced hs ht c Z hL) hs.sheets M hk hF ha hm

end BMSZ.AC
