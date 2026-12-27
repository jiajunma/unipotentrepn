import CombUnipotent.Theory.ConstantTermChain

/-! # Transitivity of normalized constant terms by a single absolutely integrable kernel -/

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
namespace Chain
variable (c : Chain p q d) {f : G → ℂ} {h : H}

def Absolute (p : Parabolic M G) (q : Parabolic H M) (f : G → ℂ) (h : H) :=
  Integrable (Function.uncurry (joint p q f h)) (p.dk.prod (q.dn.prod p.dn))

include c

theorem exchange (hf : Absolute p q f h) :
    (∫ k : d.K, d.kernel f h k ∂d.dk) =
    ∫ u : q.N, ∫ k : p.K, p.kernel f (q.embed h * u.val) k ∂p.dk ∂q.dn := by
  let := c.small
  let := c.large
  let := c.finite
  unfold Absolute at hf
  have hr := (measurePreserving_prodAssoc p.dk q.dn p.dn).integrable_comp_of_integrable hf
  have hi : Integrable
      (Function.uncurry (fun (k : p.K) (u : q.N) ↦ p.kernel f (q.embed h * u.val) k))
      (p.dk.prod q.dn) := hr.integral_prod_left
  rw [← c.compactVol.integral_comp' (d.kernel f h),← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with k hk
  rw [c.chart]
  exact integral_prod (joint p q f h k) hk

theorem transitive (hf : Absolute p q f h) :
    q.raw (p.raw f) h = d.raw f h := by
  have hm (u : q.N) : p.modulus (q.embed h * u.val) = p.modulus (q.embed h) := by
    rw [map_mul,c.unipotent,mul_one]
  rw [c.remove]
  conv_rhs => unfold raw
  rw [c.modulus,Real.sqrt_mul (q.positive h).le,Complex.ofReal_mul,
    c.exchange hf]
  simp only [raw,hm,integral_const_mul,mul_assoc]

end Chain
end CharacterSpace.Parabolic

end BMSZ.Theory
