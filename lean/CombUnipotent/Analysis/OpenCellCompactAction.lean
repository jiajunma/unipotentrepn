import CombUnipotent.Analysis.OpenCellCompactJetActual

/-! # The smaller action on full scalar sections -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {H F F' V X I U K G : Type*} [Group H] [Group G]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [TopologicalSpace X]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [MeasurableSpace K] [TopologicalSpace K] [CompactSpace K] {dk : Measure K}
  {pr : H → X} {P : Bundle pr I U}
  {τ : H → F' →L[ℂ] F'} {τ' : H → V →L[ℂ] V}
  {v : F → H → ℂ} {a : F →L[ℂ] F'} {l : F' →L[ℂ] C(K,ℂ)}
  {T : G → F' → F'} {m : G →* H} {χ : G →* ℂ}
  {S : G → Pairing F' V} {W : View dk S}


theorem continuous_graph (A : F' →ₗ[ℂ] F') (h : IsClosed (A.graph : Set (F' × F'))) :
    Continuous A := by
  have : IsUniformAddGroup A.graph := .comap A.graph.toAddSubgroup.subtype
  have : FirstCountableTopology A.graph :=
    TopologicalSpace.firstCountableTopology_induced _ (F' × F') Subtype.val
  have : CompleteSpace A.graph := h.isComplete.completeSpace_coe
  have := frechet_baire F'
  let p : A.graph →L[ℂ] F' := (ContinuousLinearMap.fst ℂ F' F').comp A.graph.subtypeL
  have hp : Function.Surjective p :=
    fun x ↦ ⟨⟨(x,A x),(A.mem_graph_iff _).mpr rfl⟩,rfl⟩
  apply ((open_of_surjective p hp).isQuotientMap p.continuous hp).continuous_iff.mpr
  exact continuous_subtypeVal.snd.congr (fun z ↦ (A.mem_graph_iff _).mp z.prop)

omit [MeasurableSpace K] [CompactSpace K] in
theorem multiplier {e : F' → F'} (hl : Function.Injective l)
    {a : K → ℂ} {f : K → K} (h : ∀ x k, l (e x) k = a k * l x (f k)) :
    ∃ A : F' →L[ℂ] F', ∀ x, A x = e x := by
  let L : F' →ₗ[ℂ] F' :=
    { toFun := e
      map_add' := fun x y ↦ by
        apply hl
        ext k
        simp only [h,map_add,add_apply,mul_add]
      map_smul' := fun c x ↦ by
        apply hl
        ext k
        simp only [h,map_smul,smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }
  have hg : (L.graph : Set (F' × F')) =
      ⋂ k, {z | l z.2 k = a k * l z.1 (f k)} := by
    ext z
    rw [Set.mem_iInter]
    change z ∈ L.graph ↔ ∀ k, l z.2 k = a k * l z.1 (f k)
    rw [L.mem_graph_iff]
    exact ⟨fun e k ↦ e.symm ▸ h _ k,fun h' ↦ hl <| ContinuousMap.ext fun k ↦
      (h' k).trans (h _ k).symm⟩
  have hc : IsClosed (L.graph : Set (F' × F')) := by
    rw [hg]
    exact isClosed_iInter fun k ↦ isClosed_eq
      ((continuous_eval_const k).comp (l.continuous.comp continuous_snd))
      (continuous_const.mul ((continuous_eval_const (f k)).comp (l.continuous.comp continuous_fst)))
  exact ⟨⟨L,continuous_graph L hc⟩,fun _ ↦ rfl⟩

variable [dk.IsOpenPosMeasure]

omit [CompactSpace K] in
theorem Principal.action (R : Principal v a W.left P τ)
    (h : ∀ᵐ k ∂dk, ∃ y c, ∀ x, W.left x k = c * R.value x y)
    (hT : ∀ g x k, W.left (T g x) k = W.ρ g k * W.left x ((W.action g).move k))
    (ht : ∀ g x y, R.value (T g x) y = χ g * R.value x (m g⁻¹ * y)) :
    ∃ π : G →* (F' →L[ℂ] F'), (∀ g x, π g x = T g x) ∧
      (∀ g x y, S g x y = S 1 (π g x) y) ∧
      (∀ x y, S 1 x y = ∫ k, W.left x k * W.dual y k ∂dk) := by
  choose B hb using fun g ↦ multiplier R.faithful (hT g)
  have h1 (x) : T 1 x = x := by
    apply (R.restrict h).detects R.faithful
    intro y
    change R.value (T 1 x) y = R.value x y
    rw [ht,inv_one,map_one,map_one,one_mul,one_mul]
  let π : G →* (F' →L[ℂ] F') :=
    { toFun := B
      map_one' := ContinuousLinearMap.ext (fun x ↦ (hb 1 x).trans (h1 x))
      map_mul' := by
        intro g l
        ext x
        change B (g*l) x = B g (B l x)
        rw [hb,hb,hb]
        apply (R.restrict h).detects R.faithful
        intro y
        change R.value (T (g*l) x) y = R.value (T g (T l x)) y
        rw [ht,ht,ht,mul_inv_rev,map_mul,map_mul,mul_assoc,mul_assoc] }
  have he (g x y) : S g x y = ∫ k, W.left (T g x) k * W.dual y k ∂dk := by
    simp_rw [hT]
    exact W.formula _ _ _
  refine ⟨π,hb,fun g x y ↦ ?_,fun x y ↦ by rw [he,h1]⟩
  rw [he,he,h1,show π g x = T g x from hb g x]

end Compact
end BMSZ.Analysis.OpenCell
