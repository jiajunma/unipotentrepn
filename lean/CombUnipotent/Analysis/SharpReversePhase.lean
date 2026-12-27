import CombUnipotent.Analysis.SharpReverse

/-! # No cancellation in the reverse order with matching compact characters -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

variable (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual)
open Symplectic.Two

variable (cS : S.CoverData) (cA : A.CoverData) (cU : U.CoverData)
  (nB : Normalized B cS.standard.line cA.standard.line)
  (nC : Normalized C cU.standard.line cS.standard.line)
  (hv : exponent S.sig.kind (imbalance A.sig) = exponent S.sig.kind (imbalance U.sig))

def Matches (S A U : Signature) :=
  exponent S.kind (imbalance A) = exponent S.kind (imbalance U)

theorem matches_ambient {S A U R : Signature} (a : ActualExtension.Ambient A U R)
    (ha : A.kind = S.kind.dual) (hu : U.kind = S.kind.dual)
    (hv : R.p = R.q ∨ ¬ unitaryGrade S.kind) : Matches S A U := by
  have he := inactive (S := R) (T := S) hv
  rw [Inactive,exponent_ambient a ha hu] at he
  exact (sub_eq_zero.mp he).symm

include hv in
theorem reverse_zeta {g : S.G} (hg : g ∈ Kernel.compact S.native.defining.data.rep)
    (x : A.G) (u : U.G) :
    zeta cS.standard.line cA.standard.line g x * zeta cU.standard.line cS.standard.line u g =
    zeta cS.standard.line cA.standard.line 1 x * zeta cU.standard.line cS.standard.line u 1 := by
  simp only [zeta,hv,cS.standard.line.one,one_zpow,mul_one,zpow_neg]
  have hn := zpow_ne_zero (exponent S.sig.kind (imbalance U.sig)) (cS.standard.line.ne hg)
  field_simp

def ReverseAligned (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m) :=
  ∀ x : A.G, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ g, reverseSlice B C x g = u * ‖reverseSlice B C x g‖

include P Q nB nC hv in
theorem reverse_aligned : ReverseAligned B C := by
  intro x
  obtain ⟨v,hv',r,rfl,hr⟩ := axis_factor cA.standard x
  obtain ⟨w,hw,s,he,hs⟩ := axis_factor cU.standard 1
  have hb := (rotates nB (Kernel.compact _).one_mem hv').norm
  have hc := (rotates nC hw (Kernel.compact _).one_mem).norm
  refine ⟨B.vacuum (1,v)*C.vacuum (w,1),by rw [norm_mul,hb,hc,mul_one],?_⟩
  intro g
  obtain ⟨u,hu,t,rfl,ht⟩ := axis_factor cS.standard g
  rw [reverseSlice,norm_mul,Complex.ofReal_mul,nB.value (Kernel.compact _).one_mem hv',
    nC.value hw (Kernel.compact _).one_mem,← reverse_zeta cS cA cU hv hu,
    mul_mul_mul_comm (zeta _ _ u v),he,← phase P nB hu hv' ht hr,← phase Q nC hw hu hs ht]

theorem ReverseAligned.absolute_eq (ha : ReverseAligned B C) (x : A.G) :
    reverseAbsolute B C x = ‖reverseAverage B C x‖ := by
  obtain ⟨u,hu,h⟩ := ha x
  have he : reverseAverage B C x = u * (reverseAbsolute B C x : ℂ) := by
    unfold reverseAverage reverseAbsolute
    rw [← integral_complex_ofReal,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall h)
  rw [he,norm_mul,hu,one_mul,Complex.norm_real]
  exact (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm

end BMSZ.Analysis.Sharp
