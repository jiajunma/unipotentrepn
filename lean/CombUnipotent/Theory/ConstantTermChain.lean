import CombUnipotent.Theory.ConstantTermCompact

/-! # Compatible compact and unipotent measures for nested real parabolics -/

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

/-- Haar normalizations and the product chart on the two radicals.
These data do not involve a representation or a character. -/
structure Chain (p : Parabolic M G) (q : Parabolic H M) (d : Parabolic H G)
    extends Compact p q where
  [unit : IsProbabilityMeasure q.dk]
  [small : SFinite q.dn]
  [large : SFinite p.dn]
  [finite : SFinite p.dk]
  embedding : ∀ h, d.embed h = p.embed (q.embed h)
  modulus : ∀ h, d.modulus h = q.modulus h * p.modulus (q.embed h)
  unipotent : ∀ n : q.N, p.modulus n.val = 1
  compact : p.K ≃ᵐ d.K
  same : ∀ k, (compact k).val = k.val
  compactVol : MeasurePreserving compact p.dk d.dk
  radical : (q.N × p.N) ≃ᵐ d.N
  product : ∀ u n, (radical (u,n)).val = p.embed u.val * n.val
  radicalVol : MeasurePreserving radical (q.dn.prod p.dn) d.dn

namespace Chain
variable (c : Chain p q d)

def joint (p : Parabolic M G) (q : Parabolic H M)
    (f : G → ℂ) (h : H) (k : p.K) (x : q.N × p.N) : ℂ :=
  f (k.val⁻¹ * p.embed (q.embed h * x.1.val) * x.2.val * k.val)

theorem chart (f : G → ℂ) (h : H) (k : p.K) :
    d.kernel f h (c.compact k) = ∫ x, joint p q f h k x ∂q.dn.prod p.dn := by
  unfold kernel
  rw [← c.radicalVol.integral_comp' (fun n : d.N ↦
    f ((c.compact k).val⁻¹ * d.embed h * n.val * (c.compact k).val))]
  apply integral_congr_ae
  filter_upwards with x
  rcases x with ⟨u,n⟩
  simp only [joint,c.same,c.embedding,c.product,map_mul,mul_assoc]

include c in
theorem remove (f : G → ℂ) (h : H) :
    q.raw (p.raw f) h = (Real.sqrt (q.modulus h) : ℂ) *
      ∫ u : q.N, p.raw f (q.embed h * u.val) ∂q.dn := by
  let := c.unit
  have e (k : q.K) : q.kernel (p.raw f) h k =
      ∫ u : q.N, p.raw f (q.embed h * u.val) ∂q.dn := by
    apply integral_congr_ae
    filter_upwards with u
    rw [mul_assoc k.val⁻¹ (q.embed h) u.val,c.toCompact.invariant]
  rw [raw]
  simp only [e,integral_const,probReal_univ,one_smul]

end Chain
end CharacterSpace.Parabolic

end BMSZ.Theory
