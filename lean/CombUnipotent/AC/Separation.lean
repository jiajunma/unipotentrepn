import CombUnipotent.AC.Basis
import CombUnipotent.Homogeneous.UniformOpen

/-! # Gluing by transitivity on affine homogeneous spaces -/

noncomputable section
namespace BMSZ.AC.Evaluation
open Module Analysis.SectionTen.Moment Homogeneous
open scoped Classical

variable {G A X : Type} [Group G] [CommRing A] [Algebra ℂ A]
  [AddCommGroup X] [Module ℂ X] [Module A X] [IsScalarTower ℂ A X]

omit [Algebra ℂ A] in
theorem component [IsReduced A] {a : A} (ha : a ≠ 0) :
    ∃ p : PrimeSpectrum A, p.asIdeal ∈ minimalPrimes A ∧ a ∉ p.asIdeal := by
  by_contra! h
  apply ha
  have hm : a ∈ (⊥ : Ideal A).radical := by
    rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
    intro I hI
    exact h ⟨I, hI.isPrime⟩ hI
  exact (mem_nilradical.mp hm).eq_zero

namespace Action
variable (D : Action G A X)

section
variable [Algebra.FiniteType ℂ A]

omit [IsScalarTower ℂ A X] in
theorem detect [IsReduced A] (a : A) (ha : ∀ g, D.point g a = 0) : a = 0 := by
  by_contra h
  obtain ⟨p,_,hp⟩ := component h
  obtain ⟨z,hz⟩ := Homogeneous.open_point (K := ℂ) p hp
  obtain ⟨g,hg⟩ := D.transitive z
  exact hz ((hg a).trans (ha g))

omit [IsScalarTower ℂ A X] in
theorem unit_ideal (I : Ideal A) (h : ∀ g, ∃ a ∈ I, D.point g a ≠ 0) : I = ⊤ := by
  by_contra he
  obtain ⟨m,hm,hI⟩ := Ideal.exists_le_maximal I he
  let _ := Ideal.Quotient.field m
  obtain ⟨y⟩ := Homogeneous.closed_point (K := ℂ) (B := A ⧸ m) (L := ℂ)
  obtain ⟨g,hg⟩ := D.transitive (y.comp (Ideal.Quotient.mkₐ ℂ m))
  obtain ⟨a,ha,hn⟩ := h g
  apply hn
  change D.z (D.r g a) = 0
  rw [← hg a]
  change y (Ideal.Quotient.mk m a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI ha),map_zero]

variable [IsReduced A]

omit [IsScalarTower ℂ A X] in
/-- A nonzero stable ideal is the unit ideal. This includes disconnected
spaces because the translates meet every complex point. -/
theorem stable_ideal (I : Ideal A) (hi : ∀ h, ∀ a ∈ I, D.r h a ∈ I)
    (h : ∃ a ∈ I, a ≠ 0) : I = ⊤ := by
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨g,hg⟩ := not_forall.mp (mt (D.detect a) hn)
  apply D.unit_ideal
  intro k
  refine ⟨_,hi (k⁻¹*g) a ha,?_⟩
  rwa [← point_mul,mul_inv_cancel_left]

/-- Translates of the lifted basis detect sections on the entire orbit. -/
theorem separated [Module.Finite A X] {x : X} (hx : ∀ g, D.value g x = 0) : x = 0 := by
  obtain ⟨b,a,ha,hb⟩ := D.lift
  have kill (w : X) (hw : ∀ g, D.value g w = 0) : (a*a) • w = 0 := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hb w)
    have hh (i) : a * c i = 0 := by
      apply D.detect
      intro g
      rw [map_mul]
      by_cases hg : D.point g a = 0
      · rw [hg,zero_mul]
      have he := congrArg (D.value g) hc
      rw [map_sum] at he
      simp_rw [value_smul,hw,smul_zero] at he
      rw [Fintype.linearIndependent_iff.mp (D.frame_independent hb hg)
        (fun j ↦ D.point g (c j)) he i,mul_zero]
    rw [mul_smul,← hc,Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← mul_smul,hh,zero_smul]
  let I : Ideal A := (⊥ : Submodule A X).colon ({x} : Set X)
  have hI : I = ⊤ := by
    apply D.unit_ideal
    intro g
    refine ⟨D.r g⁻¹ (a*a),?_,?_⟩
    · apply Submodule.mem_colon_singleton.mpr
      have he := congrArg (D.k g⁻¹) (kill (D.k g x) (fun k ↦ (D.value_mul k g x).symm.trans (hx _)))
      rw [D.semi,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
        one_apply_eq_self,map_zero] at he
      exact he
    · rw [← point_mul,mul_inv_cancel,point_one,map_mul,ha,one_mul]
      exact one_ne_zero
  have hm : (1 : A) ∈ I := by rw [hI]; trivial
  have eq : (1 : A) • x = 0 := Submodule.mem_colon_singleton.mp hm
  simpa using eq

end

/-- A multiplier allows the constant fibre vector to be represented by
an actual section after pullback to the group. -/
def multipliers (v : space D.z X) : Ideal A where
  carrier := {a | ∃ w : X, ∀ g, D.value g w = D.point g a • v}
  zero_mem' := ⟨0,fun g ↦ by rw [map_zero,map_zero,zero_smul]⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,fun g ↦ by rw [map_add,hx,hy,map_add,add_smul]⟩
  smul_mem' := by
    rintro a b ⟨x,hx⟩
    exact ⟨a • x,fun g ↦ by rw [value_smul,hx,smul_eq_mul,map_mul,mul_smul]⟩

theorem multipliers_stable (v : space D.z X) (h : G) (a : A) (ha : a ∈ D.multipliers v) :
    D.r h a ∈ D.multipliers v := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨D.k h x,fun g ↦ by rw [← value_mul,hx,point_mul]⟩

theorem unique_of_multiplier [Algebra.FiniteType ℂ A] [IsReduced A] [Module.Finite A X]
    (v : X) (h : ∃ a ∈ D.multipliers (out D.z X v), a ≠ 0) :
    ∃! w : X, (∀ g, D.k g w = w) ∧ w - v ∈ sub D.z X := by
  have hI := D.stable_ideal _ (D.multipliers_stable _) h
  obtain ⟨w,hw⟩ := (show (1 : A) ∈ D.multipliers (out D.z X v) from hI.symm ▸ Submodule.mem_top)
  simp only [map_one,one_smul] at hw
  refine ⟨w,⟨fun h ↦ ?_,?_⟩,?_⟩
  · apply sub_eq_zero.mp
    apply D.separated
    intro g
    rw [map_sub,← value_mul,hw,hw,sub_self]
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    change out D.z X (w-v) = 0
    rw [map_sub,← value_one,hw,sub_self]
  · rintro w' ⟨hk,he⟩
    have e : out D.z X (w'-v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr he
    rw [map_sub,sub_eq_zero] at e
    apply sub_eq_zero.mp
    apply D.separated
    intro g
    rw [map_sub,hw]
    change out D.z X (D.k g w') - _ = _
    rw [hk,e,sub_self]

end Action
end BMSZ.AC.Evaluation
