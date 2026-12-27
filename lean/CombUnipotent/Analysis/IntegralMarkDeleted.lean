import CombUnipotent.Analysis.IntegralMarkPlain

/-! # Exact determinant tests on the kernel of the joint stabilizer -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}

variable {a : ℂ}

omit [FiniteDimensional ℂ W] in
theorem deleted_nondegenerate (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hD : D.d = 1)
    (ha : a*a = 1) (x : W) (hx : x ∈ removed C D f a)
    (hz : ∀ y ∈ removed C D f a, D.B y x = 0) : x = 0 := by
  apply D.nondegenerate.2
  intro y
  obtain ⟨p,q,hp,hq,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hk).codisjoint y
  have hb : D.B p x = 0 := by
    have he := hx.2
    rw [ker_adjoint] at he
    exact BilinForm.mem_orthogonal_iff.mp he p hp
  have hs : D.S q ∈ ker (C.bilAdjoint D f) := by
    rw [mem_ker,← (C.mem_polarization_iff_adjoint D hd f).mp hf,mem_ker.mp hq,map_zero]
  have hm := hz (q + a • D.S q) ⟨Module.End.mem_eigenspace_iff.mpr (grade_project _ ha _),
    Submodule.add_mem _ hq (Submodule.smul_mem _ _ hs)⟩
  rw [BilinForm.add_left,BilinForm.smul_left,D.S_move,hD,one_mul,
    Module.End.mem_eigenspace_iff.mp hx.1,BilinForm.smul_right,← mul_assoc,ha,one_mul,
    ← two_mul] at hm
  rw [BilinForm.add_left,hb,zero_add]
  exact (mul_eq_zero.mp hm).resolve_left (by norm_num)

theorem deleted_vector (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hD : D.d = 1) (hε : D.ε = 1)
    (ha : a*a = 1) (hn : 0 < finrank ℂ (removed C D f a)) :
    ∃ x ∈ removed C D f a, D.B x x ≠ 0 := by
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp hn
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ removed C D f a, D.B y x.val ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (deleted_nondegenerate hd hf hk hD ha x.val x.prop h))
  exact exists_anisotropic D.B _ (fun y z ↦ by rw [D.B_swap z y,hε,one_mul]) hy x.prop hxy

theorem deleted_probe (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hD : D.d = 1) (hε : D.ε = 1)
    (s : Cover G D) (t : Cover H C)
    (ha : a = 1 ∨ a = -1) (hn : 0 < finrank ℂ (removed C D f a)) :
    ∃ l : s.stabilizer f, Probe D (C.momentRight D f) (s.rep l.val) 0 a := by
  obtain ⟨x,hx,hp⟩ := deleted_vector hd hf hk hD hε
    (show a*a = 1 by rcases ha with rfl|rfl <;> simp) hn
  have hs := Module.End.mem_eigenspace_iff.mp hx.1
  have hA : ∀ y ∈ ℂ ∙ x, D.S y ∈ ℂ ∙ x := by
    intro y hy
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨b*a,by rw [map_smul,hs,mul_smul]⟩
  have h0 (z : ↥(ℂ ∙ x)) (hz : D.B x z.val = 0) : z = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp z.prop
    rw [← hc,BilinForm.smul_right] at hz
    exact Subtype.ext (by rw [← hc,(mul_eq_zero.mp hz).resolve_right hp,zero_smul]; rfl)
  have hu : x ∈ ℂ ∙ x := Submodule.mem_span_singleton_self _
  have hc : IsCompl (ℂ ∙ x) (D.B.orthogonal (ℂ ∙ x)) := by
    apply BilinForm.isCompl_orthogonal_of_restrict_nondegenerate (reflexive D)
    exact ⟨fun z hz ↦ h0 z ((reflexive D) _ _ (hz ⟨x,hu⟩)),fun z hz ↦ h0 z (hz ⟨x,hu⟩)⟩
  obtain ⟨g,hg⟩ := reflection_exists hA hc
  obtain ⟨i,rfl⟩ := s.onto g hg.compact
  have hi : i ∈ s.stabilizer f := by
    intro y
    apply hg.pos
    intro z hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [BilinForm.smul_left,D.B_swap (f y),← C.bilAdjoint_spec,mem_ker.mp hx.2,map_zero,
      mul_zero,mul_zero]
  let l : s.stabilizer f := ⟨i,hi⟩
  have hm := s.stabilizer_matches t l
  refine ⟨l,hm.source_rows,ha,fun n b ↦ ?_⟩
  rw [deleted_rows hd hf hk s t l,hg.det (hm.stable_removed b)]
  by_cases hn : n = 0
  · by_cases hb : b = a
    · subst b
      rw [inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx),
        finrank_span_singleton (show x ≠ 0 by rintro rfl; simp at hp)]
      simp [hn]
    · have ht : x ∉ removed C D f b := by
        intro hx'
        have hne : x ≠ 0 := by rintro rfl; simp at hp
        exact hb (smul_left_injective ℂ hne
          ((Module.End.mem_eigenspace_iff.mp hx'.1).symm.trans hs))
      rw [line_meet _ ht,finrank_bot]
      simp [hn,hb]
  · simp [hn]

end BMSZ.ClassicalSpace.PolarOrbit
