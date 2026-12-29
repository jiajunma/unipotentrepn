import CombUnipotent.Annihilator.VermaEnd

/-! # A unique layer in a finite filtration at a prescribed character -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory BMSZ.Theory.Annihilator TypeAPacket Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {χ : Character R}

/-- An element acting by one at one character and zero at another. -/
theorem centre_separates {ψ : Character R} (h : ψ ≠ χ) :
    ∃ z, χ z = 1 ∧ ψ z = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ ψ a := by
    by_contra! hn
    exact h (AlgHom.ext hn).symm
  refine ⟨algebraMap ℂ _ ((χ a - ψ a)⁻¹) * (a - algebraMap ℂ _ (ψ a)),?_,?_⟩
  · simp [inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
  · simp

theorem centre_identity (h : Over χ M.ann) {z : Subalgebra.center ℂ R} (hz : χ z = 1)
    (x : M.V) : M.d z.val x = x := by
  have ha := mem.mp (h (z-1) (by rw [map_sub,map_one,hz,sub_self])) x
  change M.d (z.val-1) x = 0 at ha
  rw [map_sub,LinearMap.sub_apply,map_one,sub_eq_zero] at ha
  exact ha

theorem centre_comm (M : Fibre R) (z : Subalgebra.center ℂ R) (r : R) (x : M.V) :
    M.d z.val (M.d r x) = M.d r (M.d z.val x) := by
  rw [← mul_apply_eq_comp,← map_mul,← Subalgebra.mem_center_iff.mp z.prop,map_mul,
    mul_apply_eq_comp]

/-- A central action factoring through the given module by two intertwiners.
The inclusion and projection may be constructed using different central elements. -/
structure Through (M N : Fibre R) (χ : Character R) where
  z : Subalgebra.center ℂ R
  one : χ z = 1
  proj : M.V →ₗ[ℂ] N.V
  inc : N.V →ₗ[ℂ] M.V
  out (r x) : proj (M.d r x) = N.d r (proj x)
  inn (r x) : inc (N.d r x) = M.d r (inc x)
  formula (x) : inc (proj x) = M.d z.val x

namespace Through

theorem layer {U V : Submodule ℂ M.V} (f : Factor M N U V)
    {a b : Subalgebra.center ℂ R} (ha : χ a = 1) (hb : χ b = 1)
    (low : ∀ x ∈ U, M.d a.val x = 0)
    (high : ∀ x, M.d b.val x ∈ V) :
    Nonempty (Through M N χ) := by
  obtain ⟨s,hs⟩ := f.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr f.surj)
  let p := f.q.comp ((M.d b.val).codRestrict V high)
  let j := (M.d a.val).comp (V.subtype.comp s)
  have e (x : V) : j (f.q x) = M.d a.val x := by
    have hx : f.q (s (f.q x) - x) = 0 := by
      rw [map_sub,← LinearMap.comp_apply,hs]
      exact sub_self _
    have ht := low _ ((f.kernel _).mp hx)
    rw [Submodule.coe_sub,map_sub,sub_eq_zero] at ht
    exact ht
  refine ⟨a*b,by rw [map_mul,ha,hb,mul_one],p,j,?_,?_,?_⟩
  · intro r x
    change f.q ⟨M.d b.val (M.d r x),high _⟩ = _
    have ex : (⟨M.d b.val (M.d r x),high _⟩ : V) =
        ⟨M.d r (M.d b.val x),f.stable r ⟨_,high x⟩⟩ :=
      Subtype.ext (centre_comm M b r x)
    rw [ex]
    exact f.action r ⟨_,high x⟩
  · intro r x
    obtain ⟨v,rfl⟩ := f.surj x
    rw [← f.action,e,e]
    exact centre_comm M a r v
  · intro x
    change j (f.q ⟨M.d b.val x,high x⟩) = M.d (a.val * b.val) x
    rw [e,map_mul,mul_apply_eq_comp]

end Through

namespace Isolation

variable {I : Type} {Z : I → Fibre R} {V : Submodule ℂ M.V} {l : List I}
    (c : I → Character R) (hc : ∀ i, Over (c i) (Z i).ann)

include hc in
theorem none (s : Series M Z V l)
    (h : (l : Multiset I).filter (fun i ↦ c i = χ) = 0) :
    ∃ z, χ z = 1 ∧ ∀ x ∈ V, M.d z.val x = 0 := by
  induction s with
  | nil =>
    exact ⟨1,map_one _,fun x hx ↦ by simpa using (show x = 0 from hx)⟩
  | @add U V l i s _ f ih =>
    have hn : c i ≠ χ := by
      intro he
      have : i ∈ ((l ++ [i] : List I) : Multiset I).filter (fun j ↦ c j = χ) :=
        Multiset.mem_filter.mpr ⟨by simp,he⟩
      simp [h] at this
    obtain ⟨a,ha,hl⟩ := ih (by simpa [hn] using h)
    obtain ⟨b,hb,he⟩ := centre_separates hn
    refine ⟨a*b,by rw [map_mul,ha,hb,mul_one],fun x hx ↦ ?_⟩
    change M.d (a.val * b.val) x = 0
    rw [map_mul,mul_apply_eq_comp]
    exact hl _ (f.kills _ (hc i b he) _ hx)

include hc in
theorem slice (s : Series M Z V l) (j : I)
    (h : (l : Multiset I).filter (fun i ↦ c i = χ) = {j}) :
    ∃ (U W : Submodule ℂ M.V), Nonempty (Factor M (Z j) U W) ∧
      ∃ a b, χ a = 1 ∧ χ b = 1 ∧ (∀ x ∈ U, M.d a.val x = 0) ∧
        ∀ x ∈ V, M.d b.val x ∈ W := by
  induction s with
  | nil => simp at h
  | @add U V l i s _ f ih =>
    by_cases hn : c i = χ
    · have hij : i = j := by
        have hm : i ∈ ((l ++ [i] : List I) : Multiset I).filter (fun k ↦ c k = χ) :=
          Multiset.mem_filter.mpr ⟨by simp,hn⟩
        rwa [h,Multiset.mem_singleton] at hm
      subst i
      have he : (l : Multiset I).filter (fun i ↦ c i = χ) = 0 := by
        have he : (l : Multiset I).filter (fun i ↦ c i = χ) + {j} = 0 + {j} := by
          simpa [hn] using h
        exact add_right_cancel he
      obtain ⟨a,ha,hl⟩ := none c hc s he
      exact ⟨U,V,⟨f⟩,a,1,ha,map_one _,hl,fun x hx ↦ by simpa⟩
    obtain ⟨L,W,g,a,b,ha,hb,low,high⟩ := ih (by simpa [hn] using h)
    obtain ⟨d,hd,he⟩ := centre_separates hn
    refine ⟨L,W,g,a,b*d,ha,by rw [map_mul,hb,hd,mul_one],low,fun x hx ↦ ?_⟩
    change M.d (b.val * d.val) x ∈ W
    rw [map_mul,mul_apply_eq_comp]
    exact high _ (f.kills _ (hc i d he) _ hx)

include hc in
theorem through (s : Series M Z ⊤ l) (j : I)
    (h : (l : Multiset I).filter (fun i ↦ c i = χ) = {j}) :
    Nonempty (Through M (Z j) χ) := by
  obtain ⟨_,_,⟨f⟩,_,_,ha,hb,low,high⟩ := slice c hc s j h
  exact Through.layer f ha hb low (fun x ↦ high x Submodule.mem_top)

end Isolation

end BMSZ.Counting.Continuation.AV
