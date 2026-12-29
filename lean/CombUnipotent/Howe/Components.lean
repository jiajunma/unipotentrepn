import CombUnipotent.Howe.WeightSelection

/-!
# The three components of an invariant quadratic

Split the quadratic by its two pure restrictions and their mixed
remainder. All three are invariant when the two projections commute
with the group action.
-/

noncomputable section
namespace BMSZ.Howe
open Module
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def fixedFunctions (G : Set (End ℂ E)) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | ∀ g ∈ G, ∀ x, f (g x) = f x}
  mul_mem' := fun ha hb g hg x ↦ congrArg₂ (· * ·) (ha g hg x) (hb g hg x)
  add_mem' := fun ha hb g hg x ↦ congrArg₂ (· + ·) (ha g hg x) (hb g hg x)
  algebraMap_mem' := fun _ _ _ _ ↦ rfl

theorem homogeneous_comp {f : E → ℂ} {d : ℕ} (hf : f ∈ homogeneous E d) (p : End ℂ E) :
    f ∘ p ∈ side p d := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨L, rfl⟩ := h
    exact side_power p L d
  | zero => exact Submodule.zero_mem _
  | add f g _ _ h k => exact Submodule.add_mem _ h k
  | smul c f _ h => exact Submodule.smul_mem _ c h

namespace Split

variable (P : Split E) {G : Set (End ℂ E)} {q : E → ℂ}

def fixedGrade (G : Set (End ℂ E)) (i j : ℕ) :=
  P.bigrade i j ⊓ (fixedFunctions G).toSubmodule

theorem fixed_total (i j : ℕ) : P.fixedGrade G i j ≤ invariant G (i+j) :=
  fun _ h ↦ ⟨P.bigrade_total i j h.1, h.2⟩

theorem fixed_mul {i j k l : ℕ} {a b : E → ℂ}
    (ha : a ∈ P.fixedGrade G i j) (hb : b ∈ P.fixedGrade G k l) :
    a*b ∈ P.fixedGrade G (i+k) (j+l) := by
  refine ⟨?_, (fixedFunctions G).mul_mem ha.2 hb.2⟩
  rw [← P.bigrade_mul]
  exact Submodule.mul_mem_mul ha.1 hb.1

theorem fixed_pow {i j : ℕ} {a : E → ℂ} (ha : a ∈ P.fixedGrade G i j) (n : ℕ) :
    a ^ n ∈ P.fixedGrade G (i*n) (j*n) := by
  refine ⟨?_, (fixedFunctions G).pow_mem ha.2 n⟩
  rw [← P.bigrade_pow]
  exact Submodule.pow_mem_pow _ ha.1 n

def cross (q : E → ℂ) : E → ℂ := q - q ∘ P.pos - q ∘ P.neg

theorem cross_bigrade (hq : q ∈ homogeneous E 2) : P.cross q ∈ P.bigrade 1 1 := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨L, rfl⟩ := h
    have he : P.cross (fun x ↦ L x ^ 2) =
        (2 : ℂ) • ((fun x ↦ L (P.pos x)) * (fun x ↦ L (P.neg x))) := by
      funext x
      have hx : L x = L (P.pos x) + L (P.neg x) := by
        rw [← map_add, P.sum]
      change L x ^ 2 - L (P.pos x) ^ 2 - L (P.neg x) ^ 2 = (2 : ℂ) * (L (P.pos x) * L (P.neg x))
      rw [hx]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (side_one _ _) (side_one _ _))
  | zero =>
    rw [show P.cross 0 = 0 by ext; simp [cross]]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [show P.cross (a+b) = P.cross a + P.cross b by ext; simp [cross]; ring]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [show P.cross (c • a) = c • P.cross a by ext; simp [cross]; ring]
    exact Submodule.smul_mem _ c ha

theorem three_parts (hG : P.Stable G) (hq : q ∈ invariant G 2) :
    (q ∘ P.pos) ∈ P.fixedGrade G 2 0 ∧ P.cross q ∈ P.fixedGrade G 1 1 ∧
      (q ∘ P.neg) ∈ P.fixedGrade G 0 2 ∧ q = q ∘ P.pos + P.cross q + q ∘ P.neg := by
  have ha : q ∘ P.pos ∈ fixedFunctions G := by
    intro g h x
    exact (congrArg q (hG.1 g h x)).trans (hq.2 g h _)
  have hb : q ∘ P.neg ∈ fixedFunctions G := by
    intro g h x
    exact (congrArg q (hG.2 g h x)).trans (hq.2 g h _)
  refine ⟨⟨?_, ha⟩, ⟨P.cross_bigrade hq.1, (fixedFunctions G).sub_mem
    ((fixedFunctions G).sub_mem hq.2 ha) hb⟩, ⟨?_, hb⟩, ?_⟩
  · rw [P.bigrade_positive]
    exact homogeneous_comp hq.1 _
  · rw [P.bigrade_negative]
    exact homogeneous_comp hq.1 _
  unfold cross
  abel

end Split
end BMSZ.Howe
