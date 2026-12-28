import CombUnipotent.Theory.GoodIntegralResidualSum
import CombUnipotent.Analysis.SymplecticFullAverages
import CombUnipotent.Analysis.SymplecticSmallerFull

/-! # Lower lifts and all their quotients satisfy the full rank bound -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

variable {I : Type} [Fintype I] (Z : F.Residue I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [SeparatingDual ℂ V]
    {r : U.G → V →L[ℂ] V} {a : A.CoverData} {v : MarkedCycle}

theorem sum_quotient {u : U.CoverData} {ys : DualPart}
    {B : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalAddGroup (B i)]
    {σ : ∀ i, U.G → B i →L[ℂ] B i}
    (h : ∀ i, Controlled u ys (σ i))
    (hs : ∀ i x, Continuous fun l : U.native.K ↦ σ i l.val⁻¹ x)
    (ha : ∀ i, Accepts U.dk (fun l : U.native.K ↦ l.val⁻¹) (σ i) {κ | Continuous κ})
    (hd : ∀ i, SeparatingDual ℂ (B i)) (p : (∀ i, B i) →L[ℂ] V)
    (hp : Function.Surjective p) (he : ∀ g z, p (piAct σ g z) = r g (p z)) :
    Controlled u ys r := by
  have := separating_sum hd
  obtain ⟨M,f,hM⟩ := sum h
  obtain ⟨N,g,b,hb⟩ := f.image (strong_sum hs) (accepts_sum hs ha) p hp he
  exact ⟨N,g,fun T hT ↦ hM T (Module.support_subset_of_surjective b hb hT)⟩

abbrev lowerSpace (π : A.G →* (X →L[ℂ] X)) :=
  ∀ i, iteratedFull π (Z.d i).first (Z.d i).second

theorem lower_quotient (h : Setup s xs q) (hc : s = .Cstar) (k : Cases s xs)
    (hv : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has π v)
    (u : U.CoverData) (p : lowerSpace Z π →L[ℂ] V)
    (hp : Function.Surjective p)
    (he : ∀ g z, p (piAct (fun i ↦ ⇑(Z.lifts π i)) g z) = r g (p z)) :
    Controlled u (doubledOrbit s xs (q.1+q.2)) r := by
  have hs (i) (x) : Continuous fun l : U.native.K ↦ Z.lifts π i (l.val)⁻¹ x :=
    smaller_strong π (Z.d i).first (Z.d i).second continuous_subtypeVal.inv x
  have ha (i) : Accepts U.dk (fun l : U.native.K ↦ l.val⁻¹) (Z.lifts π i)
      {κ | Continuous κ} :=
    smaller_accepts π (Z.d i).first (Z.d i).second continuous_subtypeVal.inv
  exact sum_quotient (B := fun i ↦ iteratedFull π (Z.d i).first (Z.d i).second)
    (σ := fun i ↦ ⇑(Z.lifts π i)) (fun i ↦ lower Z h hc k hv i u) hs ha
    (fun i ↦ smaller_dual π (Z.d i).first (Z.d i).second) p hp he

end BMSZ.Theory.GoodIntegral.Residual
