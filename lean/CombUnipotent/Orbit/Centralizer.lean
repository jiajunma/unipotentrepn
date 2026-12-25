import CombUnipotent.Orbit.ParabolicRank
import CombUnipotent.Classical.RealForm
import Mathlib.GroupTheory.Index

/-!
# The centralizer index in Definition A.2

We work with the actual real group and the stabilizer of the original
isotropic space E. The common filtration is ker X ∩ im X^i.
-/

noncomputable section

namespace BMSZ.Orbit

open LinearMap Module ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def fixSpace (E : Submodule ℂ V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {a | ∀ x, a x ∈ E ↔ x ∈ E}
  one_mem' _ := Iff.rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    change a.symm x ∈ E ↔ _
    rw [← ha (a.symm x),a.apply_symm_apply]

/-- Z_G(X) in the full linear group. -/
def realCentralizer (C : ClassicalSpace V) (X : Module.End ℂ V) :=
  C.realGroup ⊓ centralizing X

/-- This relative index is [Z_G(X) : Z_G(X) ∩ Stab(E)]. -/
def orbitIndex (C : ClassicalSpace V) (X : Module.End ℂ V) (E : Submodule ℂ V) :=
  (fixSpace E).relIndex (realCentralizer C X)

def level (X : Module.End ℂ V) (i : ℕ) := ker X ⊓ range (X^i)

variable {C : ClassicalSpace V} {X : Module.End ℂ V} {E K : Submodule ℂ V}
  {g a : V ≃ₗ[ℂ] V} {i : ℕ}

theorem comm_pow {f : V → V} (h : ∀ x, X (f x) = f (X x)) (i : ℕ) (x : V) :
    (X^i) (f x) = f ((X^i) x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_eq_comp,comp_apply,comp_apply,ih,h]

theorem level_map {f : V → V} (hz : f 0 = 0) (h : ∀ x, X (f x) = f (X x))
    {x : V} (hx : x ∈ level X i) : f x ∈ level X i := by
  refine ⟨mem_ker.mpr ?_,?_⟩
  · rw [h,mem_ker.mp hx.1,hz]
  · obtain ⟨y,hy⟩ := hx.2
    exact ⟨f y,by rw [comm_pow h,hy]⟩

theorem level_zero (X : Module.End ℂ V) : level X 0 = ker X := by
  rw [level,pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,range_id,inf_top_eq]

theorem level_one (X : Module.End ℂ V) : level X 1 = ker X ⊓ range X := by
  rw [level,pow_one]

variable [FiniteDimensional ℂ V]

theorem mem_fixSpace : g ∈ fixSpace E ↔ ∀ x ∈ E, g x ∈ E := by
  refine ⟨fun h x ↦ (h x).mpr,fun h x ↦ ⟨fun hx ↦ ?_,h x⟩⟩
  have hl : E.map g.toLinearMap ≤ E := Submodule.map_le_iff_le_comap.mpr fun _ ↦ h _
  have hd := Parabolic.dim_image E g.toLinearMap
  rw [ker_eq_bot.mpr g.injective,bot_inf_eq,finrank_bot,add_zero] at hd
  rw [← Submodule.eq_of_le_of_finrank_eq hl hd] at hx
  obtain ⟨y,hy,he⟩ := hx
  exact g.injective he ▸ hy

theorem fixSpace_or (h : ∀ x ∈ E, a x ∈ E ∨ g x ∈ E) :
    a ∈ fixSpace E ∨ g ∈ fixSpace E := by
  rw [mem_fixSpace,mem_fixSpace]
  by_contra! hn
  obtain ⟨⟨x,hx,hax⟩,y,hy,hgy⟩ := hn
  have hgx := (h x hx).resolve_left hax
  have hay := (h y hy).resolve_right hgy
  rcases h (x+y) (E.add_mem hx hy) with hs|hs
  · rw [map_add] at hs
    exact hax (by simpa using E.sub_mem hs hay)
  · rw [map_add] at hs
    exact hgy (by simpa using E.sub_mem hs hgx)

/-- A canonical level always gives multiplicity one. -/
theorem index_one (C : ClassicalSpace V) (hl : E ≤ level X i)
    (hd : column X i = finrank ℂ E) : orbitIndex C X E = 1 := by
  rw [Submodule.eq_of_le_of_finrank_eq hl hd.symm,orbitIndex,Subgroup.relIndex_eq_one]
  intro a ha
  exact mem_fixSpace.mpr fun _ hx ↦ level_map (map_zero a) ha.2 hx

/-- Reduction modulo a hyperplane, without selecting a basis. -/
theorem reduce_line (hl : E ≤ K) (hd : finrank ℂ K = finrank ℂ E + 1)
    {t x : V} (ht : t ∈ K) (hne : t ∉ E) (hx : x ∈ K) : ∃ c : ℂ, x - c • t ∈ E := by
  have he : E ⊔ ℂ ∙ t = K := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le hl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht))
    · rw [hd]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left fun h ↦
        hne (h (show t ∈ E ⊔ ℂ ∙ t from Submodule.mem_sup_right (Submodule.mem_span_singleton_self t))))
  rw [← he] at hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c,by simpa using hv⟩

/-- A one-dimensional J-stable quotient rules out the quaternionic case. -/
theorem real_of_line (hl : E ≤ K) (hd : finrank ℂ K = finrank ℂ E + 1)
    (hE : ∀ x ∈ E, C.J x ∈ E) (hK : ∀ x ∈ K, C.J x ∈ K) : C.ε * C.d = 1 := by
  obtain ⟨t,ht,hn⟩ : ∃ x ∈ K, x ∉ E := by
    by_contra! hh
    have he := Submodule.finrank_mono (show K ≤ E from fun _ ↦ hh _)
    omega
  obtain ⟨c,hc⟩ := reduce_line hl hd ht hn (hK t ht)
  have hh := E.add_mem (hE _ hc) (E.smul_mem (conj c) hc)
  rw [map_sub,C.J_sq,map_smulₛₗ,smul_sub,smul_smul,sub_add_sub_cancel,← sub_smul] at hh
  have he : C.ε * C.d = conj c * c := sub_eq_zero.mp <| by
    by_contra hne
    exact hn ((E.smul_mem_iff hne).mp hh)
  rw [mul_comm (conj c),Complex.mul_conj] at he
  rcases mul_self_eq_one_iff.mp (show C.ε * C.d * (C.ε * C.d) = 1 by
    rw [mul_mul_mul_comm,C.ε_sq,C.d_sq,mul_one]) with h|h
  · exact h
  · rw [h] at he
    have he' := congrArg Complex.re he
    simp only [Complex.neg_re,Complex.one_re,Complex.ofReal_re] at he'
    exact False.elim (not_lt.mpr (Complex.normSq_nonneg c) (he' ▸ neg_one_lt_zero))

end BMSZ.Orbit
