import CombUnipotent.Howe.JointColumn
import CombUnipotent.Howe.WeylTangent

/-!
# From the ordered matrix partition to the two test lists

The longer list is a shifted partition padded to the target
rank. The shorter one has no padding. No ordering assumption
on the two dimensions is needed for the list identities.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.RootDensity Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment Fock
open BMSZ.AC BMSZ.Howe.CenterTransfer Theory.GoodOscillator BMSZ.Theory.Paper.Howe
open UniversalEnvelopingAlgebra TensorChart
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {S A : ClassicalGroup} {B B' : Type}
  [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  {v : Realization S D} {v' : Realization A D'}
  {Z Z' : Type} {C : Center S.sig Z B} {C' : Center A.sig Z' B'}
  (H : v.HarishChandra C) (H' : v'.HarishChandra C')

theorem target_list (s a : Signature) (m : ℕ) (hm : orthDim s a = m)
    (u : List ℕ) (hu : u.length = a.dim/2) :
    top s a u = shift m (s.dim/2) u := by
  rw [padded s a hu,shift,CenterTransfer.start,hm,hu,Neutral.jump]

theorem source_list (s a : Signature) (m : ℕ) (hm : orthDim s a = m)
    (u : List ℕ) (hu : u.length = a.dim/2) :
    sample (start s a) u = shift m (a.dim/2) u := by
  simp [shift,CenterTransfer.start,hm,hu]

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] (hd : S.space.IsHoweDual A.space)
    {ρ : (S.V →ₗ[ℂ] A.V) →ₗ[ℂ] End ℂ Y} (h : Quantization.CCR (S.space.howeSpace A.space hd) ρ)

theorem pre_generator (v : Realization S D) (X : matrixLie S.space) :
    ((targetWeyl hd h).comp (complexChart v).toAlgHom) (skewElement v X) =
      Quantization.quantize (S.space.howeSpace A.space hd) ρ (Fock.lie X.val 0) := by
  erw [AlgHom.comp_apply,chart_skew,targetWeyl_gen]

theorem post_generator (v' : Realization A D') (X : matrixLie A.space) :
    ((sourceWeyl hd h).comp (complexChart v').toAlgHom) (skewElement v' X) =
      Quantization.quantize (S.space.howeSpace A.space hd) ρ (Fock.lie 0 X.val) := by
  erw [AlgHom.comp_apply,chart_skew,sourceWeyl_gen]

end BMSZ.Howe.JointTest
