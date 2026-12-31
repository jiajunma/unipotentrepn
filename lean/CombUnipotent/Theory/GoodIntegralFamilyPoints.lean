import CombUnipotent.Theory.GoodIntegralFamilySources
import CombUnipotent.Theory.WavefrontFamilyPoints

/-! # One filtered family from the data on individual characters -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Directional WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

theorem smaller_vector {X : Smooth (L.obj p.tail)} (hx : Prefix W C L p.tail X)
    (j : {ψ // u.frame.native.Natural ψ}) {Y : ClassicalGroup.Sections m.U}
    (hy : SmallSections m.Z X u j.val Y) : Nonempty (VectorSection u j.val X.π Y) := by
  let N := Directional.normalized u j.val j.prop.continuous
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have z : Analytic m.Z X u j.val N.1 Y := hy.geometry j.prop N.2 _ ()
  exact z.vector Q.setup Q.member hx.series.theorem_10_9.1 (GoodGrowth.series hx.series) j.prop

theorem sectionAt_vector {X : Smooth (L.obj p.tail)} (hx : Prefix W C L p.tail X)
    (j : {ψ // u.frame.native.Natural ψ}) :
    Nonempty (VectorSection u j.val X.π (sectionAt m u hx j)) :=
  smaller_vector m u hx j (sectionAt_spec m u hx j)

/-- No existence or registration of a joint family is required. -/
theorem RegisteredTargets.assemble [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (t : RegisteredTargets m u a e)
    (h : ∃ X, Prefix W C L p.tail X) :
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
      (d : InducedFamily m.Z u {ψ // u.frame.native.Natural ψ}),
      (∀ j, Nonempty (VectorSection u j.val X.π (d.Y j))) ∧
      let J := d.parabolic m.Z u (prior_reading (k := k) m a hx e)
      J.SchmidVilonen ∧ J.Barbasch := by
  obtain ⟨X,hx,f⟩ := t h
  let I := {ψ // u.frame.native.Natural ψ}
  let P := nativeFactors m u
  let j₀ := ClassicalGroup.Family.SiegelFactors.first (L.obj p).sig.kind
  have : Nonempty I := ⟨⟨P.ψ j₀,P.natural j₀⟩⟩
  let Y := fun j : I ↦ (f j.val j.prop).choose
  have r := prior_reading (k := k) m a hx e
  obtain ⟨d,hd,sv,hi⟩ := InducedFamily.of_points m.Z u r Y (D := D)
    (fun j ↦ (f j.val j.prop).choose_spec.2)
  refine ⟨X,hx,d,fun j ↦ ?_,sv,hi⟩
  rw [hd]
  exact smaller_vector m u hx j (f j.val j.prop).choose_spec.1

end BMSZ.Theory.GoodIntegral
