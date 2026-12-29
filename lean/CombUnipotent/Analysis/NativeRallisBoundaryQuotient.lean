import CombUnipotent.Analysis.NativeRallisBoundaryIterates

/-! # The sharp power bound passes to the actual third quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests Theory.GoodIntegral
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

section
variable {U : ClassicalGroup} {I : Type} [Fintype I] {X : I → Type}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
  [∀ j, IsTopologicalAddGroup (X j)]
  {u : U.CoverData} {ys : DualPart}
  {t : ∀ j, U.G → X j →L[ℂ] X j}

set_option maxHeartbeats 750000 in
/-- One exponent works simultaneously for all factors on the product
filtration, even when the individual exponents are different. -/
theorem supported_sum (h : ∀ j, Supported u ys (t j)) :
    Supported u ys (piAct t) := by
  choose F g hz using h
  let J : Ideal (Poly U.V) := Polarized.output U.space ys
  have ha (j : I) : ∃ n : ℕ, J ^ n ≤
      Module.annihilator (Poly U.V) (F j).Gr := by
    obtain ⟨n,hn⟩ := hz j
    exact ⟨n,Cycle.power_iff.mp hn⟩
  have ha' : ∃ m : ℕ, J ^ m ≤ Module.annihilator (Poly U.V) (Layers.product F).Gr :=
    common_exponent (R := Poly U.V) (ι := I) (M := (Layers.product F).Gr)
      (V := fun j ↦ (F j).Gr) (Layers.split F) (Layers.split_injective F) J ha
  obtain ⟨m,hm⟩ := ha'
  exact ⟨Layers.product F,Layers.Good.sum g,m,Cycle.power_iff.mpr hm⟩

end

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)
  (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)} {d : A.CoverData} {v : MarkedCycle}
  (ha : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has π v)

variable [Fintype I] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [SeparatingDual ℂ Y] {r : U.G → Y →L[ℂ] Y}

include h hc i ha

set_option maxHeartbeats 1400000 in
theorem quotient_bound (u : U.CoverData) (p : Residual.lowerSpace Z π →L[ℂ] Y)
    (hp : Function.Surjective p)
    (he : ∀ g z, p (piAct (fun j ↦ ⇑(Z.lifts π j)) g z) = r g (p z)) :
    Supported u (outer xs) r := by
  have hs (j) (x) : Continuous fun k : U.native.K ↦ Z.lifts π j (k.val)⁻¹ x :=
    smaller_strong π (Z.d j).first (Z.d j).second continuous_subtypeVal.inv x
  have hav (j) : Accepts U.dk (fun k : U.native.K ↦ k.val⁻¹) (Z.lifts π j)
      {κ | Continuous κ} :=
    smaller_accepts π (Z.d j).first (Z.d j).second continuous_subtypeVal.inv
  have hd := separating_sum (fun j ↦ smaller_dual π (Z.d j).first (Z.d j).second)
  obtain ⟨L,g,m,hm⟩ := supported_sum (X := fun j ↦ iteratedFull π (Z.d j).first (Z.d j).second)
    (t := fun j ↦ ⇑(Z.lifts π j)) (lower_bound Z h hc i ha u)
  obtain ⟨N,n,b,hb⟩ := g.image (strong_sum hs) (accepts_sum hs hav) p hp he
  exact ⟨N,n,m,Cycle.power_iff.mpr ((Cycle.power_iff.mp hm).trans (annihilator_surj b hb))⟩

set_option maxHeartbeats 750000 in
theorem quotient_strict (u : U.CoverData) (p : Residual.lowerSpace Z π →L[ℂ] Y)
    (hp : Function.Surjective p)
    (he : ∀ g z, p (piAct (fun j ↦ ⇑(Z.lifts π j)) g z) = r g (p z)) :
    Supported u (doubledOrbit s xs (q.1+q.2)) r ∧
      ∀ w, (Weak.actual u (doubledOrbit s xs (q.1+q.2))).has r w → w = 0 := by
  have m := quotient_bound Z h hc i ha u p hp he
  have e := smaller_ranks h hc (spare h hc)
  exact ⟨m.mono e.1,fun _ ↦ m.zero ⟨1,e.2⟩⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
