import CombUnipotent.Orbit.PairSpace
import CombUnipotent.Orbit.JordanDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The isotropic line in the two dimensional gap after collapse -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {T : Module.End ℂ V} {P : Submodule ℂ V} {xs bs : DualPart}
  {o : Bool} {k i j : ℕ}

theorem complex_quadratic {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    ∃ z : ℂ, a * z^2 + b * z + c = 0 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (n := 2) (by decide)
  refine ⟨(d-b)/(2*a),?_⟩
  field_simp
  linear_combination hd

theorem null_vector [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V)
    (hd : 2 ≤ finrank ℂ P) : ∃ x ∈ P, x ≠ 0 ∧ B x x = 0 := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show P ≠ ⊥ by rintro rfl; simp at hd)
  by_cases ha : B x x = 0
  · exact ⟨x,hx,hx',ha⟩
  have hy : ∃ y ∈ P, y ∉ ℂ ∙ x := by
    by_contra! h
    have := Submodule.finrank_mono (show P ≤ ℂ ∙ x from h)
    rw [finrank_span_singleton hx'] at this
    omega
  obtain ⟨y,hy,hn⟩ := hy
  obtain ⟨z,hz⟩ := complex_quadratic ha (B x y + B y x) (B y y)
  refine ⟨y + z • x,P.add_mem hy (P.smul_mem _ hx),?_,?_⟩
  · intro he
    apply hn
    rw [eq_neg_of_add_eq_zero_left he]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination hz

theorem lower_lifts (ht : T ∈ C.g) (hk : P ≤ ker T) :
    level T (j+1) ≤ (C.B.orthogonal P).map (T^j) := by
  rintro _ ⟨_,y,rfl⟩
  refine ⟨T y,fun x hx ↦ ?_,by rw [pow_succ,Module.End.mul_eq_comp,comp_apply]⟩
  have hh := ht x y
  rwa [mem_ker.mp (hk hx),map_zero,LinearMap.zero_apply,zero_add] at hh

theorem pair_lower (ht : T ∈ C.g) (j : ℕ) :
    PairSpace C T j (level T (j+1)) :=
  ⟨le_rfl,inf_le_left,lower_lifts ht inf_le_left⟩

theorem pair_line (ht : T ∈ C.g) {x : V} (hx : x ∈ ker (T^(j+1)))
    (hh : C.B ((T^j) x) x = 0) :
    PairSpace C T j (level T (j+1) ⊔ ℂ ∙ ((T^j) x)) := by
  have he : level T (j+1) ⊔ ℂ ∙ ((T^j) x) ≤ ker T :=
    sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_prelevel.mpr hx).1))
  refine ⟨le_sup_left,he,sup_le (lower_lifts ht he) ?_⟩
  refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x,?_,rfl⟩)
  rw [orthogonal_sup]
  refine ⟨?_,?_⟩
  · rintro _ ⟨_,y,rfl⟩
    rw [skew_pow ht,mem_ker.mp hx,map_zero,mul_zero]
  · intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [hh]

variable [FiniteDimensional ℂ V]

theorem pair_gap (ht : T ∈ C.g) (hd : column T j = column T (j+1) + 2) :
    ∃ P : Submodule ℂ V, PairSpace C T j P ∧ finrank ℂ P = column T (j+1) + 1 := by
  obtain ⟨H,hH⟩ := Jordan.exists_head T j
  have hh := hH.dim
  obtain ⟨x,hx,hx',he⟩ := null_vector (LinearMap.comp C.B (T^j))
    (by omega : 2 ≤ finrank ℂ H)
  have hn : (T^j) x ∉ level T (j+1) :=
    fun hy ↦ hx' (Submodule.disjoint_def.mp hH.disjoint x hy hx)
  have hne : (T^j) x ≠ 0 := by intro h; exact hn (h.symm ▸ (level T (j+1)).zero_mem)
  have hi : Disjoint (level T (j+1)) (ℂ ∙ ((T^j) x)) := by
    apply Submodule.disjoint_def.mpr
    intro y hy hy'
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy'
    by_cases ha : a = 0
    · rw [ha,zero_smul]
    · exact (hn (((level T (j+1)).smul_mem_iff ha).mp hy)).elim
  refine ⟨_,pair_line ht (hH.le hx) he,?_⟩
  rw [Hermitian.dim_sup hi,finrank_span_singleton hne]
  rfl

theorem pair_space (hp : Partition o xs) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    ∃ P : Submodule ℂ V, PairSpace C T (position xs k) P ∧ finrank ℂ P = k := by
  have h := pair_columns (k := k) hp
  dsimp only at h
  simp only [hc.height] at h
  rcases h with h|h
  · exact ⟨_,pair_lower ht _,h.2⟩
  obtain ⟨P,he,hd⟩ := pair_gap (j := position xs k) ht (by omega)
  exact ⟨P,he,hd.trans h.2⟩

theorem single_flag (hp : Partition o xs) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) : ∃ P, Flag C T xs [k] P := by
  obtain ⟨P,h,hd⟩ := pair_space hp ht hc
  exact ⟨P,h.flag ht hp hc rfl hd⟩

end BMSZ.Orbit.Levi
