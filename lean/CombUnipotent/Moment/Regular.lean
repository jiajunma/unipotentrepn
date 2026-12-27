import CombUnipotent.Orbit.PolynomialRank

/-! # Regular maps of complex affine spaces and their equalizers -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

variable {E V W U : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- Every linear coordinate pulls back to a polynomial in the source coordinates. -/
def Regular (f : E → V) : Prop :=
  ∀ l : Dual ℂ V, (fun x ↦ l (f x)) ∈ Zariski.functions E

namespace Regular

theorem linear (L : E →ₗ[ℂ] V) : Regular L :=
  fun l ↦ Zariski.linear (l.comp L)

theorem const (v : V) : Regular (fun _ : E ↦ v) := fun l ↦ Zariski.constant (l v)

theorem fst : Regular (fun x : V × W ↦ x.1) := linear (LinearMap.fst ℂ V W)

theorem snd : Regular (fun x : V × W ↦ x.2) := linear (LinearMap.snd ℂ V W)

variable {f g : E → V} {h : E → W}

theorem pair (hf : Regular f) (hh : Regular h) : Regular (fun x ↦ (f x,h x)) := by
  intro l
  let a := l.comp (LinearMap.inl ℂ V W)
  let b := l.comp (LinearMap.inr ℂ V W)
  have he (x : E) : l (f x,h x) = a (f x) + b (h x) := by
    simp [a,b,← map_add]
  rw [funext he]
  exact (Zariski.functions E).add_mem (hf a) (hh b)

theorem comp {F : V → W} (hF : Regular F) (hf : Regular f) : Regular (fun x ↦ F (f x)) := by
  intro l
  have pull (q : V → ℂ) (hq : q ∈ Zariski.functions V) :
      (fun x ↦ q (f x)) ∈ Zariski.functions E := by
    unfold Zariski.functions at hq
    induction hq using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨a,rfl⟩ := hp
      exact hf a
    | algebraMap r => exact Zariski.constant r
    | add _ _ _ _ hp hq => exact (Zariski.functions E).add_mem hp hq
    | mul _ _ _ _ hp hq => exact (Zariski.functions E).mul_mem hp hq
  exact pull _ (hF l)

theorem bilinear [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] W →ₗ[ℂ] U)
    (hf : Regular f) (hh : Regular h) : Regular (fun x ↦ L (f x) (h x)) := by
  intro l
  let b := Module.finBasis ℂ V
  let t i (x : E) := b.coord i (f x) * l (L (b i) (h x))
  have he (x : E) : l (L (f x) (h x)) = ∑ i, t i x := by
    conv_lhs => rw [← b.sum_repr (f x)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      t,Basis.coord_apply]
  rw [funext he]
  exact Zariski.sum _ _ fun i _ ↦
    (Zariski.functions E).mul_mem (hf (b.coord i)) (hh (l.comp (L (b i))))

theorem compose [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
    {a : E → W →ₗ[ℂ] U} {b : E → V →ₗ[ℂ] W} (ha : Regular a) (hb : Regular b) :
    Regular (fun x ↦ a x ∘ₗ b x) :=
  bilinear (LinearMap.llcomp (σ₁₂ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ)
    (σ₂₃ := RingHom.id ℂ) ℂ V W U) ha hb

theorem equal (hf : Regular f) (hg : Regular g) :
    @IsClosed E (Zariski.topology E) {x | f x = g x} := by
  refine @IsClosed.mk E (Zariski.topology E) _ ?_
  intro x hx
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ
    (sub_ne_zero.mpr (show f x ≠ g x from hx))
  refine ⟨_,(Zariski.functions E).sub_mem (hf l) (hg l),?_,?_⟩
  · change l (f x) - l (g x) ≠ 0
    rw [← map_sub,hl]
    exact one_ne_zero
  · intro y hy he
    exact hy (sub_eq_zero.mpr (congrArg l he))

end Regular

end BMSZ.Moment
