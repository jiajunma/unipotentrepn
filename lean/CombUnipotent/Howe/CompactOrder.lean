import CombUnipotent.Howe.SmoothOrder

/-!
# The sharp order and invariant metric on the compact-source lift

The proof uses the smooth dual produced by compact integration.
The full quotient is identified with the left integral quotient
by the identity on all representatives.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters

open Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient Analysis.StarExact.full_t2
  Analysis.StarExact.full_smul

variable {S A : ClassicalGroup} [CompactSpace A.G] (Q : SchrödingerPair S A)
  {X : Action A.G} {d : A.CoverData}

theorem compact_input_order (a : CasselmanWallach d (operators X)) (μ : ℝ) :
    HasOrder d X μ := by
  obtain ⟨_,_,b⟩ := a.compact_dual
  have := b.right.separated
  have := b.right.poly
  exact ⟨Germs.action (conjugateAction (operators X)),_,b,b.compact_bound μ⟩

variable (a : CasselmanWallach Q.source (operators X))

include a

theorem compact_full_order :
    HasOrder Q.target (Q.fullObject (operators X)) ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim) := by
  obtain ⟨F,_,b⟩ := a.compact_dual
  obtain ⟨p,q,L,_,c,hb⟩ := Q.compact_lift b A.dg
  obtain ⟨e,⟨_,he⟩,_⟩ := SchrödingerPair.compact_equiv L b
  have := c.left.poly
  have := c.left.separated
  have := c.right.poly
  have := c.right.separated
  let U := Germs.action ((Analysis.Symplectic.target Q.ω).onQuotient L)
  let V := Germs.action ((Analysis.Symplectic.target Q.ω).onRight L)
  let m : Action.Match (Q.fullObject (operators X)) U := matchOfEquiv e he
  exact HasOrder.pull m ⟨V,_,c,hb⟩

theorem compact_twisted_order (χ : UnitaryCharacter A.G) (ρ : UnitaryCharacter S.G) :
    HasOrder Q.target (GoodTower.twist ρ.val (Q.fullObject (χ.twist (operators X))))
      ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim) :=
  (compact_full_order Q (X := GoodTower.twist χ.val X) (a.twist χ)).twist ρ

theorem compact_twisted_unitary [PolynormableSpace ℂ X.V] (χ : UnitaryCharacter A.G) (ρ : UnitaryCharacter S.G) :
    Unitarizable (GoodTower.twist ρ.val (Q.fullObject (χ.twist (operators X)))) :=
  GLUnitary.twist_unitary _ (fun g ↦ by rw [Complex.normSq_eq_norm_sq,ρ.unit,one_pow])
    (Q.compact_unitary (a.twist χ))

end BMSZ.Howe.SmoothTower
