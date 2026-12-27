import CombUnipotent.Analysis.PrincipalWittSource

/-! # The compact stabilizer of the first quaternionic line -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real
open QMat (zero_mul mul_zero e_mul adj_e adj_zero)

theorem first_image {g : G} {q : Quat} (h : g u = first q) (x : Quat) :
    g (first x) = first (mul q x) := by
  have he : first x = datum.R x u := by
    change first x = right x u
    simp [first,right,u,e_mul,zero_mul]
  rw [he,datum.comm,h]
  change right x (first q) = _
  simp [first,right,zero_mul]

theorem first_unit {k : K} {q : Quat} (h : k.val u = first q) : size q = 1 := by
  rw [← energy_first,← h,compact,u,energy_first,size_e]

def M : Subgroup K where
  carrier := {k | ∃ q, k.val u = first q}
  one_mem' := ⟨e,rfl⟩
  mul_mem' := by
    rintro k l ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨mul x y,?_⟩
    rw [Subgroup.coe_mul,datum.mul_apply,hy,first_image hx]
  inv_mem' := by
    rintro k ⟨q,hq⟩
    refine ⟨adj q,datum.injective k.val ?_⟩
    rw [Subgroup.coe_inv,datum.apply_inv,first_image hq,QMat.mul_adj,first_unit hq]
    rfl

theorem line (m : M) : ∃ q, m.val.val u = first q := m.property

theorem closed_M : IsClosed (M : Set K) := by
  have he : (M : Set K) = {k : K | (k.val u).2 = 0} := by
    ext k
    constructor
    · rintro ⟨q,hq⟩
      change (k.val u).2 = _
      rw [hq]
      rfl
    · intro h
      exact ⟨(k.val u).1,Prod.ext rfl h⟩
  rw [he]
  exact isClosed_eq ((g_cont u).comp continuous_subtypeVal).snd continuous_const

instance : CompactSpace M := isCompact_iff_compactSpace.mp closed_M.isCompact

theorem param_first (p : RootSpace) (q : Quat) :
    param p (first q) = exp p.1.1 • first q := by
  rw [matrix,first_fixed]
  simp [diagonal,first]

theorem fixes_last (k : K) (h : k.val u = u) : k.val last = last := by
  have he := datum.compact_J k u
  rw [h,J_u] at he
  exact neg_injective ((map_neg k.val.val.1 last).symm.trans he)

theorem identity_of_columns (d : G) (hu : d u = u)
    (hl : d last = last) (hs : (d second).2.1 = e) : d = 1 := by
  have he : d second = second := by
    have h₁ := preserves d u second
    have h₂ := preserves d last second
    rw [hu,form_u,form_u] at h₁
    rw [hl,form_last,form_last,neg_inj] at h₂
    exact Prod.ext h₂ (Prod.ext hs h₁)
  apply datum.ext
  intro x
  rw [apply_columns,hu,hl,he,decompose,datum.one_apply]

theorem unit_upper (d : G) (hu : d u = u) (hs : (d second).2.1 = e) : d ∈ B := by
  obtain ⟨b,k,hd⟩ := decompose_unipotent d hu
  have hb : b.val⁻¹ ∈ B := B.inv_mem b.property
  obtain ⟨p,hp⟩ := hb
  have he : k.val = param p * d := by rw [hp,hd,inv_mul_cancel_left]
  have h₁ : k.val u = exp p.1.1 • u := by
    rw [he,datum.mul_apply,hu,u,param_first]
  have h₂ : exp p.1.1 = 1 := by
    have h := (datum.mem_K k.val).mp k.property u u
    rw [h₁,datum.dot_smul,u_unit,mul_one] at h
    exact (sq_eq_sq₀ (exp_pos _).le zero_le_one).mp (by rw [h,one_pow])
  rw [h₂,one_smul] at h₁
  have h₃ : (d second).2.2 = 0 := by
    have h := preserves d u second
    rw [hu,form_u,form_u] at h
    exact h
  have h₄ : (k.val second).2.1 = e := by
    rw [he,datum.mul_apply,matrix]
    simp [diagonal,n,hs,h₃,mul_zero]
  rw [hd,identity_of_columns _ h₁ (fixes_last k h₁) h₄,mul_one]
  exact b.property

theorem upper (d : G) (t : ℝ) (hu : d u = exp t • u) (hs : (d second).2.1 = e) : d ∈ B := by
  have he : (axis t)⁻¹ * d ∈ B := by
    apply unit_upper
    · rw [datum.mul_apply,hu,← axis_u,datum.inv_apply]
    · rw [datum.mul_apply,axis_inverse,axis_apply]
      exact hs
  have hm := B.mul_mem (show axis t ∈ B from ⟨((t,0),0),rfl⟩) he
  rwa [mul_inv_cancel_left] at hm

end BMSZ.Analysis.Principal.Model.Witt.Three
