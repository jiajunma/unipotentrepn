import CombUnipotent.Analysis.ThetaSaturation

/-!
# Algebraic subquotients and their Hom spaces

Extend the quotient map linearly to the ambient vector space. Every
equivariance assertion involving that extension is restricted to the
upper submodule. No equivariant splitting is needed.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap

variable {K E X V : Type} [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {N M : Submodule ℂ E}

structure Factor (N M : Submodule ℂ E) (X : Type) [AddCommGroup X] [Module ℂ X] where
  q : E →ₗ[ℂ] X
  j : X →ₗ[ℂ] E
  section_mem : ∀ x, j x ∈ M
  right : ∀ x, q (j x) = x
  kernel : ∀ y ∈ M, q y = 0 ↔ y ∈ N

def Respects (N M : Submodule ℂ E) (T : Module.End ℂ E) : Prop :=
  (∀ y ∈ N, T y ∈ N) ∧ ∀ y ∈ M, T y ∈ M

theorem factor_exists (h : N < M) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : Nontrivial X),
      Nonempty (Factor N M X) := by
  let R := N.comap M.subtype
  let X := M ⧸ R
  obtain ⟨s,hs⟩ := LinearMap.exists_leftInverse_of_injective M.subtype
    (LinearMap.ker_eq_bot.mpr M.subtype_injective)
  obtain ⟨j,hj⟩ := R.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr R.mkQ_surjective)
  have he (x : M) : s x.val = x := DFunLike.congr_fun hs x
  have hn : Nontrivial X := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (M : Set E) ⊆ N from h.not_ge)
    have hh : R.mkQ ⟨x,hx⟩ ≠ 0 :=
      fun e ↦ hx' (show (⟨x,hx⟩ : M) ∈ R from (Submodule.Quotient.mk_eq_zero R).mp e)
    exact ⟨_,_,hh⟩
  refine ⟨X,inferInstance,inferInstance,hn,⟨⟨R.mkQ.comp s,M.subtype.comp j,
    fun x ↦ (j x).prop,?_,?_⟩⟩⟩
  · intro x
    change R.mkQ (s (j x).val) = x
    rw [he]
    exact DFunLike.congr_fun hj x
  intro y hy
  change R.mkQ (s (⟨y,hy⟩ : M).val) = 0 ↔ _
  rw [he]
  exact Submodule.Quotient.mk_eq_zero _

namespace Factor
variable (F : Factor N M X) {T U : Module.End ℂ E}

def op (F : Factor N M X) (T : Module.End ℂ E) : Module.End ℂ X :=
  F.q.comp (T.comp F.j)

theorem project (ht : Respects N M T) {y : E} (hy : y ∈ M) :
    F.op T (F.q y) = F.q (T y) := by
  have h : F.j (F.q y) - y ∈ N :=
    (F.kernel _ (M.sub_mem (F.section_mem _) hy)).mp (by rw [map_sub,F.right,sub_self])
  have h' := (F.kernel _ (ht.2 _ (M.sub_mem (F.section_mem _) hy))).mpr (ht.1 _ h)
  rw [map_sub,map_sub,sub_eq_zero] at h'
  exact h'

theorem commute (ht : Respects N M T) (hu : Respects N M U) (h : Commute T U) :
    Commute (F.op T) (F.op U) := by
  show F.op T * F.op U = F.op U * F.op T
  ext x
  change F.op T (F.q (U (F.j x))) = F.op U (F.q (T (F.j x)))
  rw [F.project ht (hu.2 _ (F.section_mem _)),F.project hu (ht.2 _ (F.section_mem _))]
  exact congrArg F.q (DFunLike.congr_fun h.eq (F.j x))

def induced (r : K →* Module.End ℂ E) (h : ∀ k, Respects N M (r k)) :
    K →* Module.End ℂ X where
  toFun k := F.op (r k)
  map_one' := LinearMap.ext fun x ↦ by
    rw [map_one]; exact F.right x
  map_mul' a b := LinearMap.ext fun x ↦ by
    rw [map_mul]
    exact (F.project (h a) ((h b).2 _ (F.section_mem x))).symm

theorem induced_project {r : K →* Module.End ℂ E} (h : ∀ k, Respects N M (r k))
    (k : K) {y : E} (hy : y ∈ M) : F.induced r h k (F.q y) = F.q (r k y) :=
  F.project (h k) hy

def hom (V : Type) [AddCommGroup V] [Module ℂ V] :
    Factor (maps V N) (maps V M) (V →ₗ[ℂ] X) where
  q := post V F.q
  j := post V F.j
  section_mem f := mem_maps.mpr fun _ ↦ F.section_mem _
  right f := LinearMap.ext fun v ↦ F.right (f v)
  kernel f hf := by
    rw [mem_maps]
    exact ⟨fun e v ↦ (F.kernel _ (mem_maps.mp hf v)).mp (DFunLike.congr_fun e v),
      fun h ↦ LinearMap.ext fun v ↦ (F.kernel _ (mem_maps.mp hf v)).mpr (h v)⟩

theorem hom_respects (ht : Respects N M T) (A : Module.End ℂ V) :
    Respects (maps V N) (maps V M) (ClassicalSpace.homEnd A T) :=
  ⟨fun _ hf ↦ mem_maps.mpr fun _ ↦ ht.1 _ (mem_maps.mp hf _),
    fun _ hf ↦ mem_maps.mpr fun _ ↦ ht.2 _ (mem_maps.mp hf _)⟩

theorem hom_action (s : K →* Module.End ℂ V) {r : K →* Module.End ℂ E}
    (h : ∀ k, Respects N M (r k)) (k : K) :
    (F.hom V).op (homAction s r k) = homAction s (F.induced r h) k := rfl

end Factor
end BMSZ.Analysis.SectionTen.HarishChandra
