import CombUnipotent.Analysis.IntegralGradedAverages
import CombUnipotent.Analysis.StarCompactSubspace

/-! # Schwartz generation passes through extensions -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open StarExact SectionTen.Moment MeasureTheory Filter Topology
open scoped Classical

variable {G K X U Y : Type*} [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : G →* X →L[ℂ] X} {r : G →* Y →L[ℂ] Y} {s : G →* U →L[ℂ] U}
  {i : K →* G}

omit [IsTopologicalAddGroup X] in
/-- A continuous seminorm on a subspace is dominated by a restricted
continuous seminorm on the ambient locally convex space. -/
theorem seminorm_extension_bound [PolynormableSpace ℂ X]
    (S : Submodule ℂ X) (p : Seminorm ℂ S) (hp : Continuous p) :
    ∃ q : Seminorm ℂ X, Continuous q ∧ ∀ x : S, p x ≤ q x.val := by
  have h₀ : p.ball 0 1 ∈ comap (Subtype.val : S → X) (𝓝 0) := by
    rw [show (0 : X) = (0 : S).val from rfl,← nhds_induced]
    exact Seminorm.ball_mem_nhds hp one_pos
  obtain ⟨q,hq,h⟩ := ((PolynormableSpace.hasBasis_zero_ball ℂ X).comap
    (Subtype.val : S → X)).mem_iff.mp h₀
  refine ⟨q,hq,fun x ↦ ?_⟩
  by_contra! hn
  have hx : 0 < p x := lt_of_le_of_lt (apply_nonneg q _) hn
  let c := (p x : ℂ)⁻¹
  have hc : ‖c‖ = (p x)⁻¹ := by
    rw [show c = _ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg hx.le]
  have hq' : q ((c • x : S).val) < 1 := by
    change q (c • x.val) < 1
    rwa [map_smul_eq_mul,hc,inv_mul_lt_one₀ hx]
  have h' := p.mem_ball_zero.mp (h (a := c • x) (q.mem_ball_zero.mpr hq'))
  rw [map_smul_eq_mul,hc,inv_mul_lt_one₀ hx] at h'
  exact lt_irrefl _ h'

theorem Moderate.restricted [PolynormableSpace ℂ X] {w : G → ℝ}
    (h : Moderate w t) {S : Submodule ℂ X} (hs : ∀ g x, x ∈ S → t g x ∈ S) :
    Moderate w (StarExact.restricted t S hs) := by
  intro x p hp
  obtain ⟨q,hq,hb⟩ := seminorm_extension_bound S p hp
  obtain ⟨n,C,hc⟩ := h x.val q hq
  exact ⟨n,C,fun g ↦ (hb _).trans (hc g)⟩

variable [MeasurableSpace G] {dg : Measure G} {test : Set (G → ℂ)}
  {f : U →L[ℂ] X} {q : X →L[ℂ] Y}

/-- Lift the compact finite seeds from the quotient and apply the
same scalar kernels in the middle space. The error belongs to the
leftmost representation, where a second finite family suffices. -/
theorem Generated.extension [SeparatingDual ℂ Y]
    (hf : ∀ g u, f (s g u) = t g (f u)) (hq : ∀ g x, q (t g x) = r g (q x))
    (hex : Function.Exact f q) (ha : Accepts dg id t test)
    (hl : ∀ y, FiniteOrbit i r y → ∃ x, FiniteOrbit i t x ∧ q x = y)
    (hu : Generated dg test s (FiniteOrbit i s))
    (hy : Generated dg test r (FiniteOrbit i r)) :
    Generated dg test t (FiniteOrbit i t) := by
  intro x
  obtain ⟨n,a,y,ha',hy',he⟩ := hy (q x)
  choose v hv hv' using fun j ↦ hl (y j) (hy' j)
  choose z hz using fun j ↦ ha (a j) (ha' j) (v j)
  have hqz : q (x - ∑ j,z j) = 0 := by
    rw [map_sub,sub_eq_zero,map_sum]
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [he,map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [ContinuousLinearMap.comp_apply,id_eq,hq,hv'] using (hz j (L.comp q)).symm
  obtain ⟨u,hu'⟩ := (hex _).mp hqz
  obtain ⟨m,b,w,hb,hw,he'⟩ := hu u
  refine ⟨n+m,Fin.append a b,Fin.append v (fun j ↦ f (w j)),?_,?_,fun L ↦ ?_⟩
  · intro j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact ha' j
    | right j => rw [Fin.append_right]; exact hb j
  · intro j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hv j
    | right j => rw [Fin.append_right]; exact FiniteOrbit.map f hf (hw j)
  have hL := congrArg L (eq_add_of_sub_eq' hu'.symm)
  rw [map_add,map_sum] at hL
  rw [hL,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun j _ ↦ hz j L)) ?_
  simpa only [ContinuousLinearMap.comp_apply,hf] using he' (L.comp f)

end BMSZ.Analysis.QuotientDual
