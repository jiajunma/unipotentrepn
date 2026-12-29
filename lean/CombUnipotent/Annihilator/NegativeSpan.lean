import CombUnipotent.Annihilator.TriangularSpan
import CombUnipotent.Annihilator.VermaGenerator
import CombUnipotent.Annihilator.Adjoint

/-! # Negative word generation for every cyclic highest quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {M : Fibre D.U} {ν : B.Weight} {v : M.V}

/-- The span includes the empty word and is closed under prefixing. -/
def negativeSpan (M : Fibre D.U) (v : M.V) : Submodule ℂ M.V :=
  Submodule.span ℂ (Set.range fun l ↦ M.d (word R.lower l) v)

theorem self_mem_negative (M : Fibre D.U) (v : M.V) : v ∈ R.negativeSpan M v :=
  Submodule.subset_span ⟨[],by simp [word]⟩

theorem prepend_lower (a : R.positive) {x : M.V} (hx : x ∈ R.negativeSpan M v) :
    M.d (R.lower a) x ∈ R.negativeSpan M v := by
  unfold negativeSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,rfl⟩ := hy
    exact Submodule.subset_span ⟨a::l,by simp only [word_cons,map_mul,mul_apply_eq_comp]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem on_highest (h : R.relations ν ≤ PBW.relations M v) (X : D.L) :
    M.d (D.gen X) v ∈ R.negativeSpan M v := by
  obtain ⟨b,hb,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show X ∈ B.b.toSubmodule ⊔ Submodule.span ℂ (Set.range R.negative) by
      rw [R.triangular_span]; trivial)
  rw [map_add,map_add,LinearMap.add_apply]
  apply Submodule.add_mem
  · rw [R.generator_weight h ⟨b,hb⟩]
    exact Submodule.smul_mem _ _ (R.self_mem_negative M v)
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    exact R.prepend_lower a (R.self_mem_negative M v)
  | zero => rw [map_zero,map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add,map_add,LinearMap.add_apply]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul,map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ c h

/-- Pushing an arbitrary Lie generator through the word shortens the
word both in the main term and in the commutator term. -/
theorem on_word (h : R.relations ν ≤ PBW.relations M v) (X : D.L) (l : List R.positive) :
    M.d (D.gen X) (M.d (word R.lower l) v) ∈ R.negativeSpan M v := by
  induction l generalizing X with
  | nil => simpa [word] using R.on_highest h X
  | cons a l ih =>
    have e : D.gen X * R.lower a =
        D.gen ⁅X,R.negative a⁆ + R.lower a * D.gen X := by
      exact sub_eq_iff_eq_add.mp (D.bracket_gen X (R.negative a)).symm
    rw [word_cons,map_mul,mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,e,
      map_add,LinearMap.add_apply,map_mul,mul_apply_eq_comp]
    exact Submodule.add_mem _ (ih _) (R.prepend_lower a (ih X))

theorem negative_stable (h : R.relations ν ≤ PBW.relations M v) (u : D.U) :
    ∀ x ∈ R.negativeSpan M v, M.d u x ∈ R.negativeSpan M v := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range D.gen) := by
    rw [show Algebra.adjoin ℂ (Set.range D.gen) = ⊤ from enveloping_generated D.L]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨X,rfl⟩ := hy
    intro x hx
    unfold negativeSpan at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l,rfl⟩ := hz
      exact R.on_word h X l
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
    | smul a _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i
  | algebraMap c =>
    intro x hx
    rw [M.d.commutes]
    exact Submodule.smul_mem _ c hx
  | add r s _ _ i j =>
    intro x hx
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ (i x hx) (j x hx)
  | mul r s _ _ i j =>
    intro x hx
    rw [map_mul,mul_apply_eq_comp]
    exact i _ (j x hx)

theorem lowered : R.Lowered := by
  intro ν M v h
  apply top_unique
  intro x _
  obtain ⟨u,rfl⟩ := h.2 x
  exact R.negative_stable h.1 u v (R.self_mem_negative M v)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
