import CombUnipotent.Howe.GradedTarget
import CombUnipotent.Howe.GradedPrediction
import CombUnipotent.Howe.HistoryArrow
import CombUnipotent.Analysis.IntegralCycleFamilyLeg

/-!
# Marked upper bound on the polynomial quotient

Use the symbol map of the full algebraic quotient. No smooth target,
nonvanishing hypothesis or choice of a top real orbit is needed.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized OrbitFibre.Regular Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S A : ClassicalGroup} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)] [IsScalarTower ℂ (Poly A.V) (Pol ι)]
  [IsScalarTower ℂ (Poly S.V) (Pol ι)] [SMulCommClass (Poly A.V) ℂ (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  {xs : DualPart} {w : MarkedCycle} {X : Type} [AddCommGroup X] [Module ℂ X]
  {M : HC (ClassicalLift.source S A) X}

theorem recorded_upper (Q : SchrödingerPair S A)
    (hp : Partition (Orbit.orthogonal S.sig.kind) xs)
    (hr : DualPart.RegularDescent xs (finrank ℂ A.V)) (ht : xs.sum = finrank ℂ S.V)
    (h : M.Recorded Q.source (DualPart.momentDescent xs (finrank ℂ A.V)) w)
    {T : HC (ClassicalLift.target S A) (Z.Full M)} (hT : Z.Realizes M T) :
    ∃ u, T.Recorded Q.target xs u ∧
      u ≤ MYD.formula S.sig.kind xs (A.sig.p,A.sig.q) (S.sig.p,S.sig.q) w := by
  obtain ⟨F,hF⟩ := h
  have hs := (actual_sheets Q.dual Z.chart.dual).1
  have hl := FamilyBounds.law Q.dual
  obtain ⟨ha,hw,hv,hy⟩ := F.complex_mark hs hl.left.1 hF
  obtain ⟨_,⟨m,hm⟩,_⟩ := Cycle.valid_iff.mp hv
  have := M.noetherian F.good F.agrees
  have c : Polarized S.space A.space xs α β :=
    ⟨Z.chart.dual,Z.onto,LinearMap.ker_eq_bot.mpr Z.chart.injective,Z.chart.adj,hr,ht,Z.src,Z.tgt⟩
  obtain ⟨hf,_,hb⟩ := FamilyBounds.algebraic_prediction Z.actions c
    (FamilyBounds.srcIndex S A xs) (FamilyBounds.tgtIndex S A xs)
    (FamilyBounds.src_covers Q.source.standard.line S) Q.dual hp hl ha hm hw hy
  obtain ⟨g,hg,he,_⟩ := Z.lift_good M hs.sheets F.good F.agrees
  obtain ⟨_,_,hd,hu⟩ := quotient_upper Z.actions c ha
    (table_formula (ClassicalLift.target S A) xs) hm _ hg he
  have hk : (T.K : ClassicalLift.Points S → Module.End ℂ (Z.Full M)) = Z.K M := funext hT.1
  have z := HC.record_upper (T := T) Q.target rfl hl.right.1 hl.right.2
    (fun u ↦ (hT.2 _).symm) hk.symm g hf hb hd hu
  rw [A.native.matched.signature,S.native.matched.signature] at z
  exact z

end BMSZ.AC.Model
