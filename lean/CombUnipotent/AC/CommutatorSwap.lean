import CombUnipotent.Annihilator.IterDegree

/-! # Permuting iterated commutators modulo shorter words -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Counting.Continuation AV AV.IterDegree
open scoped Classical

variable {R ι : Type} [Ring R] [Algebra ℂ R] {f : ι → R}

omit [Algebra ℂ R] in
theorem iter_append (f : ι → R) (u : R) (p l : List ι) :
    iter f u (p ++ l) = iter f (iter f u p) l := by
  induction p generalizing u with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,iter,iter,ih]

def single (f : ι → R) (t : R) (l : List ι) : R →ₗ[ℂ] R :=
  (IsLinearMap.mk' _ (linear f l)).comp
    (LinearMap.mul ℂ R t - (LinearMap.mul ℂ R).flip t)

/-- Closedness under brackets is required only of the linear span. -/
def bracketed (f : ι → R) : Prop :=
  ∀ i j, f i * f j - f j * f i ∈ Submodule.span ℂ (Set.range f)

theorem swap (hf : bracketed f) (u : R) (W : Submodule ℂ R) (p : List ι)
    (i j : ι) (l : List ι)
    (h : ∀ v : List ι, v.length < (p ++ i :: j :: l).length → iter f u v ∈ W) :
    iter f u (p ++ i :: j :: l) ∈ W ↔ iter f u (p ++ j :: i :: l) ∈ W := by
  let t := iter f u p
  have hs : Submodule.span ℂ (Set.range f) ≤ W.comap (single f t l) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have hv := h (p ++ a :: l) (by simp)
    rw [iter_append,iter] at hv
    exact hv
  have hd : iter f u (p ++ i :: j :: l) - iter f u (p ++ j :: i :: l) ∈ W := by
    rw [iter_append,iter_append,iter,iter,iter,iter]
    let L := IsLinearMap.mk' _ (linear f l)
    change L ((t * f i - f i * t) * f j - f j * (t * f i - f i * t)) -
      L ((t * f j - f j * t) * f i - f i * (t * f j - f j * t)) ∈ W
    rw [← map_sub]
    have he :
        (t * f i - f i * t) * f j - f j * (t * f i - f i * t) -
          ((t * f j - f j * t) * f i - f i * (t * f j - f j * t)) =
        t * (f i * f j - f j * f i) - (f i * f j - f j * f i) * t := by
      simp only [mul_sub,sub_mul,mul_assoc]
      abel
    rw [he]
    exact hs (hf i j)
  exact ⟨fun hx ↦ (W.sub_mem_iff_right hx).mp hd,fun hy ↦ (W.sub_mem_iff_left hy).mp hd⟩

theorem perm (hf : bracketed f) (u : R) (W : Submodule ℂ R) {l m : List ι}
    (he : l.Perm m) (p : List ι)
    (h : ∀ v : List ι, v.length < (p++l).length → iter f u v ∈ W) :
    iter f u (p++l) ∈ W ↔ iter f u (p++m) ∈ W := by
  induction he generalizing p with
  | nil => rfl
  | cons a h₁ ih =>
    simpa only [List.append_assoc,List.singleton_append] using
      ih (p++[a]) (by simpa only [List.append_assoc,List.singleton_append] using h)
  | swap a b l => exact swap hf u W p _ _ l h
  | trans h₁ h₂ ih jh =>
    exact (ih p h).trans (jh p (by simpa only [List.length_append,h₁.length_eq] using h))

end BMSZ.AC.Growth
