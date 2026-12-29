import CombUnipotent.Analysis.OpenCellInductionPicture
import CombUnipotent.LeviExtension.CompactModelProper

/-! # Scalarization of the two averages on a pure vector section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis Analysis.OpenCell Analysis.OpenCell.Induction
open MeasureTheory UniformSpace
open scoped Classical

variable {G H S E F W : Type} [Group G] [Group H] [Group S]
    [TopologicalSpace H] {K : Subgroup H}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]
    {π : G →* (E →L[ℂ] E)} {M : Induction.Model H H F W 1 π}
    [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
    [SigmaFinite μ] [MeasurableSpace S] {ds : Measure S} {η : S →* H} {θ : S → ℂ}

/-- The averaged elementary section as a linear function of the
coefficient vector, with the original Haar measure. -/
def pureChart (d : Induction.Extension μ M) (f : F) : E →ₗ[ℂ] fixed M.δ where
  toFun x := d.map (pureTensor x f)
  map_add' x y := by
    simp only [pureTensor,map_add,LinearMap.add_apply,Completion.coe_add]
  map_smul' c x := by
    simp only [pureTensor,map_smul,LinearMap.smul_apply,Completion.coe_smul,RingHom.id_apply]

theorem pureChart_pair (P : Picture M K) (d : Induction.Extension μ M)
    (ι : G →* H) (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hb : ∀ k, P.base k = (k : H)) {b : H → ℂ} {f : F}
    (hf : ∀ y, M.value f y = ∫ s, θ s * b (y⁻¹ * η s) ∂ds)
    (k : K) (v : E) (L : E →L[ℂ] ℂ) :
    L (P.ev k (pureChart d f v)) =
      ∫ g, ∫ s, b (chartArgument K.subtype ι η (k,g,s)) *
        L (θ s • π g v) ∂ds ∂μ := by
  have h := ((d.formula v f (P.base k)) L).2
  change L (M.fib.ev (P.base k) (d.map (pureTensor v f)).val) = _
  rw [h]
  apply integral_congr_ae
  filter_upwards with g
  rw [MonoidHom.one_apply,one_mul,hl,hb,hf,map_smul,smul_eq_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with s
  simp only [chartArgument,map_inv,mul_inv_rev,inv_inv,Subgroup.subtype_apply,
    map_smul,smul_eq_mul,mul_assoc,mul_left_comm]

end BMSZ.Theory.LeviExtension
