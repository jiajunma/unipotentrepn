import CombUnipotent.Analysis.OpenCellCompactLocalized

/-! # Dense evaluation for the two-fold Levi covering in (7.11) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped InnerProductSpace
variable {G H S : Type*} [Group G] [Group H] [Group S]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H]
  {η : S →* H} {ι : G →* H} {θ : S → ℂ}
  {I X V : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → X} {P : Bundle pr I V}
variable {E F W : Type*}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}
  {ev : H → F →L[ℂ] ℂ}
variable [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
  [MeasurableMul G] [μ.IsMulLeftInvariant] [SigmaFinite μ] [IsUniformAddGroup E]
  [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]

/-- Descent of the twisted fibre representation to the image Levi.
This allows a nontrivial common central kernel. -/
def Compatible (ι : G →* H) (η : S →* H) (θ : S → ℂ)
    (χ : G →* ℂ) (ρ : G → E →L[ℂ] E) : Prop :=
  ∀ g s, ι g = η s → ∀ x, χ g • ρ g x = θ s • x

omit [IsTopologicalGroup H] [T2Space H] in
set_option maxHeartbeats 800000 in
theorem covered_dense (d : Extension μ M)
    (ha : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hd : ∀ w, Continuous fun g ↦ M.δ g w)
    (Q : Cosets P η θ) (h : P.Contains ev) (hv : ∀ y f, ev y f = M.value f y)
    (hc : Continuous pr) (hi : Continuous ι) (hp : LocalProper P (fun g ↦ pr (ι g⁻¹)))
    (he : Compatible ι η θ χ ρ) :
    DenseRange (fun w : fixed M.δ ↦ M.fib.ev 1 w.val) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  have hN : (fun z ↦ z + x) ⁻¹' U ∈ 𝓝 (0 : E) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hU)
  obtain ⟨p,hp',hu⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hN
  obtain ⟨i,h₀⟩ := P.cover (pr 1)
  obtain ⟨f,_,hf,hf'⟩ := localized Q h i h₀
  let T (g : G) := M.fib.ev 1 (M.δ g (M.elementary x f))
  have ht : Continuous T := (M.fib.ev _).continuous.comp (hd _)
  have hT (g : G) : T g = ev (ι g⁻¹) f • χ g • ρ g x := by
    unfold T
    rw [M.elementary_eval,ha,mul_one,hv,smul_smul,mul_comm]
  let S₀ := {g | p (T g - x) < 1/2}
  have ho : IsOpen S₀ := isOpen_lt (hp'.comp (ht.sub continuous_const)) continuous_const
  have hh : ∀ g, pr (ι g⁻¹) = pr (ι 1⁻¹) → g ∈ S₀ := by
    intro g hg
    rw [inv_one,map_one] at hg
    obtain ⟨s,hs⟩ := (Q.quotient _ _).mp hg
    rw [mul_one] at hs
    have hh' : ι g = η s⁻¹ := by rw [map_inv,← hs,← map_inv,inv_inv]
    have e : T g = x := by
      rw [hT,he g s⁻¹ hh' x,hs,smul_smul,mul_comm]
      have e₀ := hf s⁻¹
      rw [inv_inv] at e₀
      rw [e₀,one_smul]
    change p (T g - x) < 1/2
    simp [e]
  obtain ⟨b,w,hb,hk,hw,hw',hn,h₁,hs,hg⟩ :=
    hp.bump (hc.comp (hi.comp continuous_inv)) i (by simpa using h₀) ho hh
  obtain ⟨f',he'⟩ := hf' b hb hk
  let a : ℂ := ↑(∫ g, w g ∂μ)
  let z := d.map (pureTensor x f')
  have hr : Frechet.Represents μ (fun g ↦ (w g : ℂ) • T g) (M.fib.ev 1 z.val) := by
    have e (g) : (w g : ℂ) • T g = (χ g * M.value f' (M.a g 1)) • ρ g x := by
      rw [hT,hg,ha,mul_one,← hv,he',smul_smul,smul_smul,mul_comm]
    simp_rw [e]
    exact d.formula x f' _
  refine ⟨M.fib.ev 1 (a⁻¹ • z.val),?_,⟨a⁻¹ • z,rfl⟩⟩
  have h' : a⁻¹ • M.fib.ev 1 z.val - x ∈ p.ball 0 1 :=
    p.mem_ball_zero.mpr (integral_small hw hw' hn h₁ hp' (fun _ h ↦ hs h) hr)
  rw [map_smul]
  simpa only [Set.mem_preimage,sub_add_cancel] using hu h'
end Compact
end BMSZ.Analysis.OpenCell
