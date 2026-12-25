import CombUnipotent.Orbit.Centralizer

/-!
# A hyperbolic plane in the kernel filtration

For i = 0,1 the relevant pairing is B(X^i x,y), on the preimage of
ker X ∩ im X^i. We construct a real vector of nonzero norm and prove
that a reflection in that vector accounts for the entire index.
-/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {X : Module.End ℂ V} {E : Submodule ℂ V} {i : ℕ}

theorem skew_pow (h : X ∈ C.g) (n : ℕ) (x y : V) :
    C.B ((X^n) x) y = (-1 : ℂ)^n * C.B x ((X^n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' X,Module.End.mul_eq_comp,comp_apply,eq_neg_of_add_eq_zero_left (h _ y),
      ih,← Module.End.mul_eq_comp,← pow_succ' X,pow_succ X,Module.End.mul_eq_comp,comp_apply,
      pow_succ (-1 : ℂ)]
    ring

theorem orthogonal_ker_pow [FiniteDimensional ℂ V] (h : X ∈ C.g) (n : ℕ) :
    C.B.orthogonal (ker (X^n)) = range (X^n) := by
  have hr : C.B.orthogonal (range (X^n)) = ker (X^n) := by
    ext y
    rw [BilinForm.mem_orthogonal_iff,mem_ker]
    constructor
    · intro hy
      apply C.nondegenerate.2
      intro x
      have hxy := hy _ ⟨x,rfl⟩
      rw [skew_pow h] at hxy
      exact (mul_eq_zero.mp hxy).resolve_left (by simp)
    · rintro hy _ ⟨x,rfl⟩
      rw [skew_pow h,hy,map_zero,mul_zero]
  rw [← hr,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]

/-- A linear functional nonzero on a complexification is nonzero on real points. -/
theorem real_witness (hJ : C.ε * C.d = 1) (hE : ∀ x ∈ E, C.J x ∈ E)
    {f : V →ₗ[ℂ] ℂ} {v : V} (hv : v ∈ E) (hf : f v ≠ 0) :
    ∃ x ∈ E, C.J x = x ∧ f x ≠ 0 := by
  have he : C.J (C.J v) = v := by rw [C.J_sq,hJ,one_smul]
  by_contra! h
  have h₁ := h _ (E.add_mem hv (hE _ hv)) (by rw [map_add,he,add_comm])
  have h₂ := h _ (E.smul_mem Complex.I (E.sub_mem hv (hE _ hv))) (by
    rw [map_smulₛₗ,map_sub,he,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  rw [map_add] at h₁
  rw [map_smul,map_sub,smul_eq_mul,mul_eq_zero] at h₂
  exact hf (by linear_combination (h₁ + h₂.resolve_left Complex.I_ne_zero) / 2)

theorem mem_prelevel {x : V} :
    (X^i) x ∈ level X i ↔ x ∈ ker (X^(i+1)) := by
  rw [level,Submodule.mem_inf,mem_ker,mem_ker,pow_succ',Module.End.mul_eq_comp,comp_apply]
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,⟨x,rfl⟩⟩⟩

/-- A codimension-one isotropic subspace with nontrivial pairing on the
level. The gap in the next column excludes the radical hyperplane. -/
structure DoubleLevel (C : ClassicalSpace V) (X : Module.End ℂ V)
    (E : Submodule ℂ V) (i : ℕ) : Prop where
  skew : X ∈ C.g
  real : C.IsReal X
  stable : ∀ x ∈ E, C.J x ∈ E
  sub : E ≤ level X i
  cod : column X i = finrank ℂ E + 1
  lower : column X (i+1) < finrank ℂ E
  symm : ∀ x y, C.B ((X^i) x) y = C.B ((X^i) y) x
  iso : ∀ x y, (X^i) x ∈ E → (X^i) y ∈ E → C.B ((X^i) x) y = 0

namespace DoubleLevel

variable [FiniteDimensional ℂ V] (h : DoubleLevel C X E i)
include h

theorem real_square : C.ε * C.d = 1 :=
  real_of_line h.sub h.cod h.stable fun _ hx ↦
    level_map (map_zero C.J) (fun v ↦ (h.real v).symm) hx

theorem nontrivial_pair :
    ∃ x y, (X^i) x ∈ E ∧ (X^i) y ∈ level X i ∧ C.B ((X^i) x) y ≠ 0 := by
  by_contra! he
  apply h.lower.not_ge
  apply Submodule.finrank_mono (show E ≤ level X (i+1) from ?_)
  intro v hv
  refine ⟨(h.sub hv).1,?_⟩
  rw [← orthogonal_ker_pow h.skew]
  obtain ⟨x,rfl⟩ := (h.sub hv).2
  intro y hy
  exact reflexive C _ _ (he x y hv (mem_prelevel.mpr hy))

theorem real_pair :
    ∃ x y, (X^i) x ∈ E ∧ (X^i) y ∈ level X i ∧ C.J x = x ∧ C.J y = y ∧
      C.B ((X^i) x) y ≠ 0 := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h.nontrivial_pair
  have hmap (z : V) (n : ℕ) := comm_pow (f := C.J) (fun v ↦ (h.real v).symm) n z
  have hr (z : V) (hz : z ∈ ker (X^(i+1))) : C.J z ∈ ker (X^(i+1)) := by
    rw [mem_ker,hmap,mem_ker.mp hz,map_zero]
  obtain ⟨t,ht,hjt,hxt⟩ := real_witness h.real_square hr (mem_prelevel.mp hy) hxy
  have hq (z : V) (hz : z ∈ E.comap (X^i)) : C.J z ∈ E.comap (X^i) := by
    rw [Submodule.mem_comap,hmap]
    exact h.stable _ hz
  obtain ⟨s,hs,hjs,hst⟩ := real_witness h.real_square hq (v := x) (f := C.B ((X^i) t))
    hx (by rw [h.symm]; exact hxt)
  exact ⟨s,t,hs,mem_prelevel.mpr ht,hjs,hjt,by rwa [h.symm]⟩

/-- A real reflecting vector with a witness that the reflection moves E. -/
theorem reflecting_vector :
    ∃ x t, (X^i) x ∈ E ∧ (X^i) t ∈ level X i ∧ C.J t = t ∧
      C.B ((X^i) x) t ≠ 0 ∧ C.B ((X^i) t) t ≠ 0 := by
  obtain ⟨x,y,hx,hy,hjx,hjy,hxy⟩ := h.real_pair
  by_cases hyy : C.B ((X^i) y) y = 0
  · refine ⟨x,x+y,hx,by rw [map_add]; exact (level X i).add_mem (h.sub hx) hy,
      by rw [map_add,hjx,hjy],?_,?_⟩
    · rwa [map_add,h.iso x x hx hx,zero_add]
    · simp only [map_add,LinearMap.add_apply,h.iso x x hx hx,h.symm y x,hyy,zero_add,add_zero]
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) hxy
  · exact ⟨x,y,hx,hy,hjy,hxy,hyy⟩

/-- Every null vector of the level belongs to one of the two hyperplanes. -/
theorem alternatives {t : V} (ht : (X^i) t ∈ level X i) (hn : C.B ((X^i) t) t ≠ 0)
    (w : V) (hw : (X^i) w ∈ level X i) (hq : C.B ((X^i) w) w = 0) :
    (X^i) w ∈ E ∨
    (X^i) w - (2 * C.B ((X^i) w) t / C.B ((X^i) t) t) • (X^i) t ∈ E := by
  have hne : (X^i) t ∉ E := fun he ↦ hn (h.iso t t he he)
  obtain ⟨c,hc⟩ := reduce_line h.sub h.cod ht hne hw
  by_cases hz : c = 0
  · exact Or.inl (by simpa [hz] using hc)
  right
  have hl : (X^i) (w - c • t) ∈ E := by rw [map_sub,map_smul]; exact hc
  have he := h.iso _ _ hl hl
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hq] at he
  rw [h.symm t w] at he
  have hval : 2 * C.B ((X^i) w) t / C.B ((X^i) t) t = c := by
    apply (div_eq_iff hn).mpr
    apply mul_left_cancel₀ hz
    linear_combination -he
  rwa [hval]

/-- The same proof works for length one and length two. The required
centralizing isometry only has to induce the indicated reflection. -/
theorem index_two_of_reflection {x t : V} (hx : (X^i) x ∈ E)
    (ht : (X^i) t ∈ level X i) (hxt : C.B ((X^i) x) t ≠ 0)
    (hn : C.B ((X^i) t) t ≠ 0) {a : V ≃ₗ[ℂ] V} (ha : a ∈ realCentralizer C X)
    (hs : ∀ v, (X^i) v ∈ level X i → a ((X^i) v) =
      (X^i) v - (2 * C.B ((X^i) v) t / C.B ((X^i) t) t) • (X^i) t) :
    orbitIndex C X E = 2 := by
  apply Subgroup.relIndex_eq_two_iff_exists_notMem_and'.mpr
  refine ⟨a,ha,?_,?_⟩
  · intro he
    have he' := (he _).mpr hx
    rw [hs x (h.sub hx)] at he'
    have hm := E.sub_mem hx he'
    rw [sub_sub_cancel] at hm
    have htE := (E.smul_mem_iff (div_ne_zero (mul_ne_zero (by norm_num) hxt) hn)).mp hm
    exact hn (h.iso t t htE htE)
  · intro g hg
    apply fixSpace_or
    intro v hv
    obtain ⟨y,rfl⟩ := (h.sub hv).2
    have hcomm := comm_pow (X := X) (f := g) hg.2 i y
    have hy : (X^i) (g y) ∈ level X i := hcomm.symm ▸ level_map (map_zero g) hg.2 (h.sub hv)
    have hq : C.B ((X^i) (g y)) (g y) = 0 := by
      rw [hcomm,hg.1.1,h.iso y y hv hv]
    rw [mul_apply_eq_comp,← hcomm,hs _ hy]
    exact (h.alternatives ht hn _ hy hq).symm

end DoubleLevel
end BMSZ.Orbit
