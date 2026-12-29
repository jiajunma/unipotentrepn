import CombUnipotent.Analysis.NativeRallisSourceSeparating
import CombUnipotent.Analysis.NativeRallisSourceCofinalForm

/-! # Continuous Hilbert norms dominating all continuous seminorms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {A : ClassicalGroup} {d : A.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : A.G →* (E →L[ℂ] E)}

/-- The norm can be chosen invariant under the native maximal compact
subgroup. Its translation cost is a power of the defining operator norm
truncated below by one. -/
theorem majorant (a : CasselmanWallach d π) (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ p : BMSZ.Howe.Scale.Controlled π, HasForm p.p ∧ ExactCost π p.p ∧
      (∀ x, p.p x = 0 → x = 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, q x ≤ C * p.p x := by
  obtain ⟨t,ht,hi⟩ := separating_norm a
  obtain ⟨r,hr,C,hC,hb⟩ := cofinal_form a t ht hi (t.p ⊔ q) (t.cont.sup hq)
  obtain ⟨p,hp,he,L,hL,hl⟩ := improved_norm a.toSmoothModerate r hr
  have h (x) : (t.p ⊔ q) x ≤ C * L * p.p x := (hb x).trans
    ((mul_le_mul_of_nonneg_left (hl x) hC.le).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨p,hp,he,fun x hx ↦ hi _ ?_,C*L,mul_pos hC hL,fun x ↦
    ((show q ≤ t.p ⊔ q from le_sup_right) x).trans (h x)⟩
  have h' := ((show t.p ≤ t.p ⊔ q from le_sup_left) x).trans (h x)
  rw [hx,mul_zero] at h'
  exact le_antisymm h' (apply_nonneg _ _)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
