import CombUnipotent.Homogeneous.RegularAt

/-! # Operations on regular germs on an orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

variable {A : CoordAlg K X} {B : CoordAlg K Y} {C : CoordAlg K Z}
variable {f g : X → K} {x : X}

namespace RegAt

theorem constant (A : CoordAlg K X) (k : K) (x : X) : RegAt A (fun _ ↦ k) x :=
  polynomial (constant_mem A k) _

theorem inv (hf : RegAt A f x) (hx : f x ≠ 0) : RegAt A (fun t ↦ (f t)⁻¹) x := by
  obtain ⟨p,q,hq,h⟩ := hf
  have hp := (h x).symm ▸ mul_ne_zero hq hx
  refine regular_iff.mpr ⟨q,p,hp,fun t ht ↦ ?_⟩
  rw [h] at ht ⊢
  have hq' := left_ne_zero_of_mul ht
  rw [div_mul_eq_div_div,div_self hq',one_div]

theorem div (hf : RegAt A f x) (hg : RegAt A g x) (hx : g x ≠ 0) :
    RegAt A (fun t ↦ f t / g t) x := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hx)

theorem congr (hf : RegAt A f x) (p : A) (hp : p.val x ≠ 0)
    (h : ∀ t, p.val t ≠ 0 → f t = g t) : RegAt A g x := by
  obtain ⟨u,v,hv,he⟩ := hf
  refine ⟨p*u,p*v,mul_ne_zero hp hv,fun t ↦ ?_⟩
  change p.val t * u.val t = p.val t * v.val t * g t
  by_cases ht : p.val t = 0
  · simp [ht]
  rw [he,h t ht,mul_assoc]

theorem sum {ι : Type*} (s : Finset ι) (v : ι → X → K) (hv : ∀ i ∈ s, RegAt A (v i) x) :
    RegAt A (fun t ↦ ∑ i ∈ s, v i t) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant A 0 x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hv _ (Finset.mem_insert_of_mem hj))

end RegAt

end BMSZ.Homogeneous
