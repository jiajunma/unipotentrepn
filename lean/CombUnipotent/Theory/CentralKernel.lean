import CombUnipotent.Theory.CentralDuflo

/-! # The maximal ideal over a central character and its defining equations -/

noncomputable section
namespace BMSZ.Theory.Central
open scoped Classical

open BMSZ.Theory.TypeAPacket

variable {R : Type} [Ring R] [Algebra ℂ R]
    {I M : TwoSidedIdeal R} {χ ψ : Character R}

/-- Central character equations, in the original noncommutative algebra. -/
def relation (χ : Character R) (x : Subalgebra.center ℂ R) :=
  x.val - algebraMap ℂ R (χ x)

theorem relation_mem (h : Over χ I) (x : Subalgebra.center ℂ R) :
    relation χ x ∈ I := by
  have hx : χ (x - algebraMap ℂ _ (χ x)) = 0 := by
    rw [map_sub,AlgHom.commutes]; exact sub_self _
  exact h _ hx

theorem over_of_generators {A : Set (Subalgebra.center ℂ R)}
    (hA : Algebra.adjoin ℂ A = ⊤) (hr : ∀ x ∈ A, relation χ x ∈ I) : Over χ I := by
  intro z hz
  have hm : z ∈ Algebra.adjoin ℂ A := by rw [hA]; trivial
  suffices h : relation χ z ∈ I by simpa [relation,hz] using h
  refine Algebra.adjoin_induction (motive := fun x _ ↦ relation χ x ∈ I)
    hr ?_ ?_ ?_ hm
  · intro c
    simp only [relation,AlgHom.commutes,Subalgebra.coe_algebraMap,show (algebraMap ℂ ℂ) c = c from rfl,sub_self]
    exact I.zero_mem
  · intro x y _ _ hx hy
    rw [show relation χ (x+y) = relation χ x + relation χ y by
      simp only [relation,Subalgebra.coe_add,map_add]; abel]
    exact I.add_mem hx hy
  · intro x y _ _ hx hy
    rw [show relation χ (x*y) =
      x.val * relation χ y + relation χ x * (algebraMap ℂ R (χ y)) by
      simp only [relation,Subalgebra.coe_mul,map_mul,mul_sub,sub_mul]
      abel]
    exact I.add_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hx)

theorem character_unique (hi : I ≠ ⊤) (hχ : Over χ I) (hψ : Over ψ I) : χ = ψ := by
  ext x
  have h : algebraMap ℂ R (χ x - ψ x) ∈ I := by
    have hh := I.sub_mem (relation_mem hψ x) (relation_mem hχ x)
    simpa only [relation,sub_sub_sub_cancel_left,map_sub] using hh
  by_contra hn
  have hm := I.mul_mem_left (algebraMap ℂ R (χ x - ψ x)⁻¹) _ h
  rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hn),map_one] at hm
  exact hi (I.one_mem_iff.mp hm)

theorem over_le (u : Duflo R) (hi : I ≠ ⊤) (h : Over χ I) : I ≤ maximal u χ := by
  obtain ⟨M,hM,hm⟩ := extend hi
  have he : M = maximal u χ :=
    (u χ).unique ⟨hm,fun _ hx ↦ hM (h _ hx)⟩ (maximal_spec u χ)
  exact hM.trans_eq he

theorem maximal_injective (u : Duflo R) : Function.Injective (maximal u) := by
  intro χ ψ he
  have h := maximal_spec u χ
  rw [he] at h
  exact character_unique h.1.1 h.2 (maximal_spec u ψ).2

end BMSZ.Theory.Central
