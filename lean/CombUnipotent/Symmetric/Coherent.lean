import CombUnipotent.Symmetric.Coefficients

/-! # From the classical orbit and KLV data to one product of type A Hom dimensions -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}
open Wreath.Source CrossAction
open BMSZ.Counting.Cartans (OrbitTable)

attribute [local instance] CrossAction.pairAction

/-- Input for a single type A factor in §7.1. -/
structure Factor (A : FDRep ℂ (S n)) (T : Cartans n) where
  table : OrbitTable (S n)
  standard : table.Standard (realize A)
  charts : Charts table T

/-- The standard indices remain separate from the Cartan orbits.
Here the ambient group is already restricted to the two factors. -/
structure Comparison (ρ : FDRep ℂ (S n × S m)) (L : Cartans n) (R : Cartans m) where
  left : FDRep ℂ (S n)
  right : FDRep ℂ (S m)
  bad : Factor left L
  good : Factor right R
  X : Type
  Y : Type
  Z : Type
  [fx : Finite X]
  [fy : Finite Y]
  [fz : Finite Z]
  [actX : MulAction (S n) X]
  [actY : MulAction (S m) Y]
  [actZ : MulAction (S n × S m) Z]
  paste : X × Y → Z
  frames : Frames (MonoidHom.id (S n × S m)) paste
  single : frames.Single
  b : Basis X ℂ left.V
  b' : Basis X ℂ left.V
  g : Basis Y ℂ right.V
  g' : Basis Y ℂ right.V
  t : Basis Z ℂ ρ.V
  t' : Basis Z ℂ ρ.V
  matrices : KLV (outer (realize left) (realize right)) (realize ρ)
    (b.tensorProduct g) (b'.tensorProduct g') t t' paste

attribute [instance] Comparison.fx Comparison.fy Comparison.fz
  Comparison.actX Comparison.actY Comparison.actZ

theorem hom_eq {G V W U : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ G U) {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (h : Nonempty (ρ.Equiv σ)) :
    finrank ℂ (τ.IntertwiningMap ρ) = finrank ℂ (τ.IntertwiningMap σ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom,char_iff.mpr h]

theorem product_hom {G H V W U : Type} [Group G] [Group H] [Finite G] [Finite H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (A : Representation ℂ G V) (B : Representation ℂ H W)
    (X : FDRep ℂ G) (Y : FDRep ℂ H)
    {ρ : Representation ℂ (G × H) U}
    (h : Nonempty (ρ.Equiv (outer (realize X) (realize Y)))) :
    finrank ℂ ((outer A B).IntertwiningMap ρ) =
      finrank ℂ (A.IntertwiningMap (realize X)) * finrank ℂ (B.IntertwiningMap (realize Y)) :=
  (hom_eq (outer A B) h).trans (outer_hom A B (realize X) (realize Y))

namespace Comparison
variable {ρ : FDRep ℂ (S n × S m)} {L : Cartans n} {R : Cartans m}
  (D : Comparison ρ L R)

include D in
theorem iso : Nonempty ((realize ρ).Equiv (outer L.rep R.rep)) := by
  have he := char_iff.mpr (CrossAction.ordinary D.frames D.single D.matrices)
  apply char_iff.mp
  funext ⟨x,y⟩
  rw [← he,char_outer,char_outer,char_iff.mpr (D.bad.charts.iso D.bad.standard),
    char_iff.mpr (D.good.charts.iso D.good.standard)]

include D in
theorem multiplicity (p : Nat.Partition n) (q : Nat.Partition m) :
    finrank ℂ ((outer (young p) (young q)).IntertwiningMap (realize ρ)) =
      L.mult p * R.mult q := by
  exact product_hom (young p) (young q) (FDRep.of L.rep) (FDRep.of R.rep) D.iso

end Comparison

end BMSZ.Counting.Symmetric
