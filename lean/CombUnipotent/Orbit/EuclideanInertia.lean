import CombUnipotent.Orbit.EuclideanTopology
import CombUnipotent.Orbit.RealNilpotent

/-! # Local constancy of signed diagrams on a fixed nilpotent shape -/

noncomputable section

namespace BMSZ.Orbit.Euclidean
open Module LinearMap Filter Topology
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {X Y : Module.End ℂ V} {n m r : ℕ} {δ : ℝ}

local instance matrixTopology : TopologicalSpace (Module.End ℂ V) := topology _

theorem form_entry (C : ClassicalSpace V) (n : ℕ) (x y : V) :
    Continuous fun T : Module.End ℂ V ↦ C.B ((T^n) x) (C.J y) :=
  polynomial (Zariski.power_entry n x (C.B.flip (C.J y)))

theorem frame_continuous (C : ClassicalSpace V) (n : ℕ) (δ : ℝ) (f : (Fin r → ℂ) →ₗ[ℂ] V) :
    Continuous fun z : Module.End ℂ V × (Fin r → ℂ) ↦
      δ * (primitive C z.1 n (f z.2) (f z.2)).re := by
  let b := Pi.basisFun ℂ (Fin r)
  have he (z : Fin r → ℂ) : f z = ∑ i, z i • f (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    simp [map_sum,b]
  apply continuous_const.mul
  refine Complex.continuous_re.comp (f := fun z : Module.End ℂ V × (Fin r → ℂ) ↦
    primitive C z.1 n (f z.2) (f z.2)) ?_
  unfold primitive
  apply continuous_const.mul
  conv => arg 1; ext z; rw [he]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hi := (continuous_apply i).comp (continuous_snd (X := Module.End ℂ V) (Y := Fin r → ℂ))
  have hj := (continuous_apply j).comp (continuous_snd (X := Module.End ℂ V) (Y := Fin r → ℂ))
  exact (Complex.continuous_conj.comp hi).mul (hj.mul
    ((form_entry C n (f (b j)) (f (b i))).comp continuous_fst))

theorem positive_near {E : Type*} [TopologicalSpace E] {X : E}
    (g : E → (Fin r → ℂ) → ℝ) (hg : Continuous fun z : E × (Fin r → ℂ) ↦ g z.1 z.2)
    (h : ∀ z, z ≠ 0 → 0 < g X z) :
    ∀ᶠ Y in 𝓝 X, ∀ z ∈ Metric.sphere (0 : Fin r → ℂ) 1, 0 < g Y z := by
  have ho := isOpen_lt (continuous_const (y := 0)) hg
  have hk := isCompact_sphere (0 : Fin r → ℂ) 1
  obtain ⟨U,W,hu,_,hx,hw,hh⟩ := generalized_tube_lemma
    (isCompact_singleton (x := X)) hk ho (by
      rintro ⟨Y,z⟩ ⟨hy,hz⟩
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact h z (by rintro rfl; simp at hz))
  filter_upwards [hu.mem_nhds (hx (Set.mem_singleton X))] with Y hy z hz
  exact @hh (Y,z) ⟨hy,hw hz⟩

theorem frame_near (f : (Fin r → ℂ) →ₗ[ℂ] V)
    (h : ∀ z, z ≠ 0 → 0 < δ * (primitive C X n (f z) (f z)).re) :
    ∀ᶠ Y in 𝓝 X, ∀ z, z ≠ 0 → 0 < δ * (primitive C Y n (f z) (f z)).re := by
  have hh := positive_near (X := X) (fun Y z ↦ δ * (primitive C Y n (f z) (f z)).re)
    (frame_continuous C n δ f) h
  filter_upwards [hh] with Y hy z hz
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have hs : c • z ∈ Metric.sphere (0 : Fin r → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have ht := hy _ hs
  rw [map_smul,primitive_smul,mul_left_comm] at ht
  exact pos_of_mul_pos_right ht (Complex.normSq_nonneg _)

theorem index_near (h : RealElement C X) (n : ℕ) (δ : ℝ) :
    ∀ᶠ Y in 𝓝 X, ∀ k : RealElement C Y,
      (h.form n).index δ ⊤ ≤ (k.form n).index δ ⊤ := by
  obtain ⟨f,hf,hp⟩ := ((h.form n).frame_spec δ ⊤).1
  filter_upwards [frame_near (C := C) (X := X) (n := n) (δ := δ) f hp] with Y hy k
  exact ((k.form n).frame_spec δ ⊤).2 ⟨f,hf,hy⟩

theorem total_near (h : RealElement C X) (hx : IsNilpotent X) :
    ∀ᶠ Y in 𝓝 X, ∀ k : RealElement C Y, (∀ i, powerRank X i = powerRank Y i) →
      ∀ i, h.total i = k.total i := by
  obtain ⟨m,hm⟩ := hx
  have ht : ∀ᶠ Y in 𝓝 X, ∀ i ∈ Set.Iio m, ∀ k : RealElement C Y, h.total i ≤ k.total i := by
    apply (Set.finite_Iio m).eventually_all.mpr
    intro i _
    filter_upwards [index_near h i 1,index_near h i (-1)] with Y hy hz k
    exact ⟨hy k,hz k⟩
  filter_upwards [ht] with Y hy k hr i
  have he := (h.total_size i).trans ((hr i).trans (k.total_size i).symm)
  have hl : h.total i ≤ k.total i := by
    by_cases hi : i < m
    · exact hy i hi k
    · rw [(h.vanishing (pow_eq_zero_of_le (le_of_not_gt hi) hm)).1]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨ha,hb⟩ := hl
  exact Prod.ext (by omega) (by omega)

/-- In a neighbourhood of X every real skew matrix with the same power
ranks is in its real isometry orbit. -/
theorem conjugate_near (h : RealElement C X) (hx : IsNilpotent X) :
    ∀ᶠ Y in 𝓝 X, RealElement C Y → (∀ i, powerRank X i = powerRank Y i) →
      ∃ e, Conjugate C C X Y e := by
  filter_upwards [total_near h hx] with Y hy k hr
  have hk : IsNilpotent Y := by
    obtain ⟨m,hm⟩ := hx
    have := hr m
    rw [powerRank,powerRank,hm,range_zero,finrank_bot] at this
    exact ⟨m,range_eq_bot.mp (Submodule.finrank_eq_zero.mp this.symm)⟩
  apply (real_nilpotent_iff rfl rfl h k hx hk).mpr
  intro n
  have hc : column X (n+1) = column Y (n+1) := by
    have hh := rank_step X (n+1)
    rw [hr,hr,rank_step Y (n+1)] at hh
    exact (Nat.add_right_cancel hh).symm
  have ht := h.total_step n
  rw [hy k hr,hy k hr,hc,k.total_step n] at ht
  exact (add_right_cancel (add_right_cancel ht)).symm

end BMSZ.Orbit.Euclidean
