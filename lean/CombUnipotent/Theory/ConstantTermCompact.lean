import CombUnipotent.Theory.DistributionExpansion

/-! # Remove the extra compact average in a tower of normalized inductions -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory
namespace CharacterSpace.Parabolic

attribute [local instance] measK measN

variable {G M H : Type} [Group G] [Group M] [Group H]
    {p : Parabolic M G} {q : Parabolic H M} {d : Parabolic H G}

def kernel (p : Parabolic M G) (f : G → ℂ) (m : M) (k : p.K) : ℂ :=
  ∫ n : p.N, f (k.val⁻¹ * p.embed m * n.val * k.val) ∂p.dn

def raw (p : Parabolic M G) (f : G → ℂ) (m : M) : ℂ :=
  (Real.sqrt (p.modulus m) : ℂ) * ∫ k : p.K, p.kernel f m k ∂p.dk

theorem raw_eq (f : p.target.test) : (p.constantTerm f).val = p.raw f.val :=
  funext (p.integral f)

/-- The image of the smaller compact subgroup lies in the larger one.
Its conjugation action on the unipotent radical preserves Haar measure. -/
structure Compact (p : Parabolic M G) (q : Parabolic H M) where
  [mul : MeasurableMul p.K]
  [haar : p.dk.IsMulLeftInvariant]
  inside : ∀ k : q.K, p.embed k.val ∈ p.K
  normal : q.K → (p.N ≃ᵐ p.N)
  conjugate : ∀ k n, (normal k n).val = p.embed k.val * n.val * (p.embed k.val)⁻¹
  volume : ∀ k, MeasurePreserving (normal k) p.dn p.dn

namespace Compact
variable (t : Compact p q)

def incl (k : q.K) : p.K := ⟨p.embed k.val,t.inside k⟩

theorem shift (k : q.K) (f : G → ℂ) (m : M) (l : p.K) :
    p.kernel f (k.val⁻¹ * m * k.val) l = p.kernel f m (t.incl k * l) := by
  unfold kernel
  rw [← (t.volume k).integral_comp' (fun n : p.N ↦
    f ((t.incl k * l).val⁻¹ * p.embed m * n.val * (t.incl k * l).val))]
  apply integral_congr_ae
  filter_upwards with n
  simp only [t.conjugate,Subgroup.coe_mul,incl,map_mul,map_inv]
  congr 1
  group

include t in
theorem invariant (k : q.K) (f : G → ℂ) (m : M) :
    p.raw f (k.val⁻¹ * m * k.val) = p.raw f m := by
  let := t.mul
  let := t.haar
  have h : p.modulus (k.val⁻¹ * m * k.val) = p.modulus m := by
    rw [map_mul,mul_comm _ (p.modulus k.val),← map_mul,mul_inv_cancel_left]
  rw [raw,raw,h,show p.kernel f (k.val⁻¹ * m * k.val) =
    (fun l ↦ p.kernel f m (t.incl k * l)) from funext (t.shift k f m)]
  rw [integral_mul_left_eq_self]

end Compact
end CharacterSpace.Parabolic

end BMSZ.Theory
