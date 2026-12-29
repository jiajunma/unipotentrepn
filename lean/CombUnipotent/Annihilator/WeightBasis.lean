import CombUnipotent.Annihilator.SimpleDiscrete

/-! # Diagonal Cartan action on submodules and quotients -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {X M N : Fibre D.U}

/-- Simultaneous diagonalization, with no multiplicity bound. -/
def WeightBasis (B : Flag D) (X : Fibre D.U) : Prop :=
  ∃ (ι : Type) (b : Basis ι ℂ X.V) (ω : ι → B.Weight), B.EigenBasis (M := X) b ω

def eigenvectors (B : Flag D) (X : Fibre D.U) : Set X.V :=
  {x | ∃ μ, x ∈ B.spaceAt X μ}

theorem weightBasis_of_span (h : ⊤ ≤ Submodule.span ℂ (B.eigenvectors X)) :
    B.WeightBasis X := by
  let v := fun i : B.eigenvectors X ↦ i.val
  obtain ⟨κ,f,_,hs,hi⟩ := exists_linearIndependent' ℂ v
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range (v ∘ f)) := by
    rw [hs,show Set.range v = B.eigenvectors X from Subtype.range_val]
    exact h
  have hw (i : κ) : ∃ μ, v (f i) ∈ B.spaceAt X μ := (f i).prop
  choose ω hω using hw
  refine ⟨κ,Basis.mk hi ht,ω,fun i ↦ ?_⟩
  rw [Basis.mk_apply]
  exact hω i

theorem WeightBasis.push (h : B.WeightBasis M) (q : M.V →ₗ[ℂ] N.V)
    (onto : Function.Surjective q)
    (hm : ∀ u x, N.d u (q x) = q (M.d u x)) : B.WeightBasis N := by
  obtain ⟨ι,b,ω,hb⟩ := h
  apply weightBasis_of_span
  intro x _
  obtain ⟨y,rfl⟩ := onto x
  rw [← decomposition b y,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (show q (b i) ∈ B.eigenvectors N from ⟨ω i,fun H ↦ by rw [hm,hb i H,map_smul]⟩))

/-- Reduce the support of the image by subtracting a Cartan eigenvalue.
Two distinct values give two reductions whose difference recovers the input. -/
theorem WeightBasis.pull (h : B.WeightBasis M) (q : N.V →ₗ[ℂ] M.V)
    (inj : Function.Injective q) (hm : ∀ u x, q (N.d u x) = M.d u (q x)) :
    B.WeightBasis N := by
  obtain ⟨ι,b,ω,hb⟩ := h
  let S := Submodule.span ℂ (B.eigenvectors N)
  have shrink (x : N.V) (i : ι) (hi : i ∈ (b.repr (q x)).support) (H : B.h) :
      (b.repr (q (N.d (D.gen H.val) x - ω i H • x))).support ⊂
        (b.repr (q x)).support := by
    have value (j : ι) : b.coord j (q (N.d (D.gen H.val) x - ω i H • x)) =
        (ω j H - ω i H) * b.coord j (q x) := by
      rw [map_sub,hm,map_smul,map_sub,hb.on_coord,map_smul,smul_eq_mul,sub_mul]
    refine ⟨fun j hj ↦ Finsupp.mem_support_iff.mpr (fun he ↦
      Finsupp.mem_support_iff.mp hj ((value j).trans (by rw [show b.coord j (q x) = 0 from he,mul_zero]))),
      fun he ↦ Finsupp.mem_support_iff.mp (he hi) ?_⟩
    exact (value i).trans (by rw [sub_self,zero_mul])
  have step (n : ℕ) (x : N.V) (le : (b.repr (q x)).support.card ≤ n) : x ∈ S := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      let s := (b.repr (q x)).support
      by_cases he : ∃ μ, ∀ i ∈ s, ω i = μ
      · obtain ⟨μ,hμ⟩ := he
        have e : q x ∈ B.spaceAt M μ := by
          rw [← decomposition b (q x)]
          exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hμ i hi ▸ hb i)
        refine Submodule.subset_span (show x ∈ B.eigenvectors N from ⟨μ,fun H ↦ inj ?_⟩)
        rw [hm,map_smul,e H]
      have hs : s.Nonempty := by
        by_contra hn
        exact he ⟨0,fun i hi ↦ (hn ⟨i,hi⟩).elim⟩
      obtain ⟨i,hi⟩ := hs
      have hj' : ∃ j ∈ s, ω j ≠ ω i := by
        by_contra! h
        exact he ⟨ω i,h⟩
      obtain ⟨j,hj,hji⟩ := hj'
      have hn : (⇑(ω j) : B.h → ℂ) ≠ ⇑(ω i) := fun e ↦ hji (DFunLike.coe_injective e)
      obtain ⟨H,hH⟩ := Function.ne_iff.mp hn
      have hk (k : ι) (hk : k ∈ s) : N.d (D.gen H.val) x - ω k H • x ∈ S :=
        ih _ ((Finset.card_lt_card (shrink x k hk H)).trans_le le) _ le_rfl
      have hh := S.sub_mem (hk i hi) (hk j hj)
      rw [show ∀ a b c : N.V, a-b-(a-c)=c-b by intros; abel,← sub_smul] at hh
      exact (S.smul_mem_iff (sub_ne_zero.mpr hH)).mp hh
  exact weightBasis_of_span (fun x _ ↦ step _ x le_rfl)

end BMSZ.Counting.Continuation.AV.Flag
