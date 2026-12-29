import CombUnipotent.Annihilator.RootPath

/-! # Finite support tests on triangular actions -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

def Triangular (b : Basis (Fin n) ℂ V) (x : Module.End ℂ V) (a : Fin n → ℂ) : Prop :=
  ∀ i, x (b i) - a i • b i ∈ Submodule.span ℂ (b '' {j | j < i})

namespace Triangular
variable {b : Basis (Fin n) ℂ V} {x y : Module.End ℂ V} {a d : Fin n → ℂ}

theorem scalar (b : Basis (Fin n) ℂ V) (t : ℂ) :
    Triangular b (algebraMap ℂ (Module.End ℂ V) t) (fun _ ↦ t) := by
  intro i
  simp [Algebra.algebraMap_eq_smul_one]

theorem add (h : Triangular b x a) (g : Triangular b y d) :
    Triangular b (x+y) (fun i ↦ a i+d i) := by
  intro i
  rw [LinearMap.add_apply,add_smul,add_sub_add_comm]
  exact Submodule.add_mem _ (h i) (g i)

theorem map (h : Triangular b x a) (i : Fin n) (v : V)
    (hv : v ∈ Submodule.span ℂ (b '' {j | j < i})) :
    x v ∈ Submodule.span ℂ (b '' {j | j < i}) := by
  let S := Submodule.span ℂ (b '' {j | j < i})
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,hj,rfl⟩ := hu
    have hs : b j ∈ S := Submodule.subset_span ⟨j,hj,rfl⟩
    have ht : x (b j) - a j • b j ∈ S :=
      Submodule.span_mono (Set.image_mono (show {k | k < j} ⊆ {k | k < i} from fun k h' ↦ lt_trans (show k < j from h') (show j < i from hj))) (h j)
    exact (S.sub_mem_iff_left (S.smul_mem (a j) hs)).mp ht
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ h g => rw [map_add]; exact S.add_mem h g
  | smul t _ _ h => rw [map_smul]; exact S.smul_mem t h

theorem mul (h : Triangular b x a) (g : Triangular b y d) :
    Triangular b (x*y) (fun i ↦ a i*d i) := by
  intro i
  let S := Submodule.span ℂ (b '' {j | j < i})
  have t := S.add_mem (h.map i _ (g i)) (S.smul_mem (d i) (h i))
  rwa [map_sub,map_smul,smul_sub,smul_smul,mul_comm (d i),
    sub_add_sub_cancel] at t

theorem trace (h : Triangular b x a) : LinearMap.trace ℂ V x = ∑ i, a i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  have hw : b.repr (x (b i) - a i • b i) i = 0 := by
    by_contra e
    exact lt_irrefl i ((b.mem_span_image.mp (h i)) (Finsupp.mem_support_iff.mpr e))
  simpa [LinearMap.toMatrix_apply,sub_eq_zero] using hw

end Triangular

/-- An individual test for each point of the union of the two supports
suffices. The test functions are allowed to have other values elsewhere. -/
theorem multiset_tests {L : Type} (s t : Multiset L)
    (test : ∀ i : L, ∃ f : L → ℂ, (∀ j ∈ s.toFinset ∪ t.toFinset, f j = if j = i then 1 else 0) ∧
      (s.map f).sum = (t.map f).sum) : s = t := by
  have count (l : Multiset L) (i : L) (f : L → ℂ)
      (h : ∀ j ∈ l, f j = if j = i then 1 else 0) : (l.map f).sum = (l.count i : ℂ) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | @cons a l ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,h a (by simp),ih (fun j hj ↦ h j (by simp [hj]))]
      by_cases he : a = i
      · simp [he,add_comm]
      simp [he,Ne.symm he]
  apply Multiset.ext.mpr
  intro i
  obtain ⟨f,hf,h⟩ := test i
  rw [count s i f (fun j hj ↦ hf j (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hj))),
    count t i f (fun j hj ↦ hf j (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hj)))] at h
  exact_mod_cast h

end BMSZ.Counting.Continuation.AV
