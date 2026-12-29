import CombUnipotent.LeviExtension.CompactModelChart
import CombUnipotent.LeviExtension.CompactModelAdmissible
import CombUnipotent.Theory.OperatorAction
import CombUnipotent.Theory.WavefrontColumnBaire

/-! # Admissibility on the original right translation model -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Induction
open WavefrontRow.Incidence.Germs
open scoped Classical

variable {G H E F W : Type} [Group G] [Group H]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    {π : G →* (E →L[ℂ] E)} {M : Model H H F W 1 π}
    [TopologicalSpace H] {K : Subgroup H}
    (P : Picture M K)

variable [T2Space E] [T2Space W] [ContinuousSMul ℂ W]
    {L : Subgroup G}

theorem chart_admissible [IsUniformAddGroup E] [SeparatingDual ℂ E]
    (ι : G →* H) (hi : ∀ l : L, ι l ∈ K)
    (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (hx : Column.Admissible L (action π)) :
    Column.Admissible K (action M.target) := by
  let : SeparatingDual ℂ (action π).V := (inferInstance : SeparatingDual ℂ E)
  refine admissible_of_compact_evaluation (Y := action M.target) hx P.ev
    (fun k w ↦ by
      change P.ev 1 (M.target k w) = P.ev k w
      simpa using chart_translate P hr hb w 1 k)
    P.detect (fun l ↦ ⟨ι l, hi l⟩) (fun _ ↦ 1) ?_
  intro l k w
  change π l (M.fib.ev (P.base k) w.val) =
    (1 : ℂ) • M.fib.ev (P.base (⟨ι l,hi l⟩ * k)) w.val
  rw [one_smul,hb,hb,Subgroup.coe_mul]
  exact (chart_covariance ι hl w l k).symm

/-- Baire's theorem on the smaller group suffices. No finiteness
hypothesis on the induced module is required. -/
theorem admissible_of_types [SeparatingDual ℂ E] [IsUniformAddGroup E]
    [FirstCountableTopology E] [CompleteSpace E]
    (hc : Analysis.QuotientDual.CountableTypes L.subtype π) :
    Column.Admissible L (action π) := by
  have h : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  intro S _
  exact Column.coefficients π h hc S

end BMSZ.Theory.LeviExtension
