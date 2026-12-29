import CombUnipotent.Howe.JointLists

/-!
# Joint tests with orthogonal target

The source can have any rank up to and including the target
rank. The same flag coefficient restricts to the two required
highest coefficients before the change of oscillator model.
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
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
  (hd : S.space.IsHoweDual A.space) (hr : A.sig.dim/2 ≤ S.sig.dim/2)
  {ρ : (S.V →ₗ[ℂ] A.V) →ₗ[ℂ] End ℂ Y} (h : Quantization.CCR (S.space.howeSpace A.space hd) ρ)
include hr

theorem direct_tests (hm : orthDim S.sig A.sig = S.sig.dim)
    {o : Orthogonal S.space S.sig.dim} {s : Symplectic A.space A.sig.dim}
    (a : OrthogonalChart o (skewElement v) H.roots)
    (b : SymplecticChart s (skewElement v') H'.roots) :
    Tests H H' ((targetWeyl hd h).comp (complexChart v).toAlgHom)
      ((sourceWeyl hd h).comp (complexChart v').toAlgHom) := by
  let t := direct hd
  let d := letters_ccr (t.phase o s b.even)
  refine change_tests hd d h _ _ ?_
  intro u hu e
  let r : u.length ≤ S.sig.dim/2 := hu.le.trans hr
  let c : u.length ≤ A.sig.dim/2 := hu.le
  rw [target_list _ _ _ hm u hu,source_list _ _ _ hm u hu]
  refine ⟨test u r c,t.row_highest e r c a _ s b.even ?_,t.col_highest e r c b _ o ?_⟩
  · intro X
    exact ⟨Fock.lie X.val 0,lie_mem hd X.prop A.space.g.zero_mem,
      direct_row hd X.prop,pre_generator hd d v X⟩
  intro X
  exact ⟨Fock.lie 0 X.val,lie_mem hd S.space.g.zero_mem X.prop,
    direct_col hd X.val,post_generator hd d v' X⟩

end BMSZ.Howe.JointTest
