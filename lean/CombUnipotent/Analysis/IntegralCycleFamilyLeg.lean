import CombUnipotent.Analysis.IntegralCycleFamilyLaw

/-! # The bound on one leg in the common normalization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot

variable {S A : ClassicalGroup} {xs : DualPart}
  (a : S.CoverData) (d : A.CoverData)
  (hd : A.sig.kind = S.sig.kind.dual) {C : InductionStep.Associated.{0} S.G}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  (hn : Two.Normalized Ω a.standard.line d.standard.line)
  {w : MarkedCycle}

abbrev srcIndex (S A : ClassicalGroup) (xs : DualPart) :=
  (orbitRanks_placed A.space (DualPart.momentDescent xs (finrank ℂ A.V))).index (src S A)

abbrev tgtIndex (S A : ClassicalGroup) (xs : DualPart) :=
  (orbitRanks_placed S.space xs).index (dualCover (tgt S A))

include hd in
theorem target_reads (e : interpretation a xs C) :
    Reads (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite (root S.space S.sig.kind) C :=
  Reads.change (index S xs) (shared_covers a) a.finite (shared_normal S) (shared_correction S)
    (tgtIndex S A xs) (tgt_covers a.standard.line A) rfl (law hd).right.1 (law hd).right.2 e

abbrev Bound (xs : DualPart) (Ω : Oscillator (S.G × A.G) l)
    (r : A.G →* (X →L[ℂ] X)) (p : MarkedCycle) :=
  Dominated (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite
    (Symplectic.full Ω r) (root S.space S.sig.kind) p

include hd D hn in
theorem bound (hp : Partition (BMSZ.Orbit.orthogonal S.sig.kind) xs)
    (hr : DualPart.RegularDescent xs (finrank ℂ A.V)) (ht : xs.sum = finrank ℂ S.V)
    (hu : Layers.Admits A.dk A.native.K.subtype r)
    (h : onOrbit d (DualPart.momentDescent xs (finrank ℂ A.V)) r w) :
    Bound a xs Ω r
      (MYD.formula S.sig.kind xs (A.sig.p,A.sig.q) (S.sig.p,S.sig.q) w) := by
  have hm := Marked.change (index A _) (shared_covers d) d.finite (shared_normal A)
    (shared_correction A) (srcIndex S A xs) (src_covers d.standard.line S) rfl
    (law hd).left.1 (law hd).left.2 h
  have z := geometric (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite Ω d.finite
    (src_covers d.standard.line S) (agreement a.standard.line d.standard.line hn) D
    (srcIndex S A xs) hd hp (law hd) hu hm hr ht
  rw [A.native.matched.signature,S.native.matched.signature] at z
  exact z

include hd in
theorem Bound.upper (e : interpretation a xs C) (h : Bound a xs Ω r w) :
    InductionStep.Upper C Ω r w :=
  FamilyBounds.upper (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite
    (law hd).right.1 (law hd).right.2 (target_reads a hd e) Ω h

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {E : Pairing X Y} {P₁ : Seminorm ℂ (CompletedTensor X (Model l))}
  {P₂ : Seminorm ℂ (CompletedTensor Y (Model l))} {c : ℝ}
  (I : MatrixIntegral A.dg (Symplectic.coefficients r E) (fun g ↦ Ω.coeff (1,g)) P₁ P₂ c)

include hd in
theorem Bound.input (e : interpretation a xs C) (h : Bound a xs Ω r w)
    {p : MarkedCycle} (hp : C.has ((Symplectic.target Ω).onQuotient I) p) :
    onOrbit a xs ((Symplectic.target Ω).onQuotient I) p := by
  have hm := quotient_marked (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite
    (law hd).right.1 (law hd).right.2 (target_reads a hd e) Ω I h hp
  exact Marked.change (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite
    (law hd).right.1 (law hd).right.2 (index S xs) (shared_covers a) rfl
    (shared_normal S) (shared_correction S) hm

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
