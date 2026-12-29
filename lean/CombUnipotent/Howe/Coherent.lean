import CombUnipotent.Howe.Bidegree

/-!
# Coherent vectors in a creation grade

The nondegenerate bilinear form pairs the two phases. Its powers give
a spanning family on either summand. Every matrix coefficient of this
family is homogeneous in the parameter, by finite dimensional duality.
-/

noncomputable section
namespace BMSZ.Howe.Split
open Module
variable {E : Type*} [AddCommGroup E] [Module ℂ E] (P : Split E) (H : ClassicalSpace E)

structure Paired : Prop where
  input : ∀ x y, H.B (P.pos x) (P.pos y) = 0
  output : ∀ x y, H.B (P.neg x) (P.neg y) = 0

abbrev Grade (i : ℕ) := side P.neg i

def vector (i : ℕ) (x : E) : P.Grade i :=
  ⟨fun y ↦ H.B (P.neg y) (P.pos x) ^ i, side_power P.neg (H.B.flip (P.pos x)) i⟩

theorem vector_apply (i : ℕ) (x y : E) :
    (P.vector H i x).val y = H.B (P.neg y) (P.pos x) ^ i := rfl

theorem vector_pos {i : ℕ} {x y : E} (h : P.pos x = P.pos y) :
    P.vector H i x = P.vector H i y := by
  apply Subtype.ext
  funext z
  rw [P.vector_apply, P.vector_apply, h]

theorem grade_neg {i : ℕ} (p : P.Grade i) (x : E) :
    p.val (P.neg x) = p.val x := side_ext p.prop (P.neg_neg x)

variable [FiniteDimensional ℂ E]

theorem vector_coefficient (i : ℕ) (L : Dual ℂ (P.Grade i)) :
    (fun x ↦ L (P.vector H i x)) ∈ side P.pos i := by
  have : FiniteDimensional ℂ (P.Grade i) := side_finite _ _
  let ev : E → Dual ℂ (P.Grade i) := fun y ↦
    (LinearMap.proj y).comp (P.Grade i).subtype
  have hl : L ∈ Submodule.span ℂ (Set.range ev) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro f hf
    have hz : f = 0 := by
      apply Subtype.ext
      funext x
      exact ((Submodule.mem_iInf _).mp hf x : ev x f = 0)
    rw [hz]
    exact Submodule.zero_mem _
  induction hl using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    exact side_power P.pos (H.B (P.neg x)) i
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

variable {P H} (hp : P.Paired H)

include hp

theorem output_functional (L : Dual ℂ E) : ∃ x, ∀ y, H.B (P.neg y) (P.pos x) = L (P.neg y) := by
  obtain ⟨x, hx⟩ := (H.B.flip.toDual H.nondegenerate.flip).surjective L
  refine ⟨x, fun y ↦ ?_⟩
  have h : H.B (P.neg y) x = L (P.neg y) := DFunLike.congr_fun hx _
  rw [← h]
  calc
    _ = H.B (P.neg y) (P.pos x + P.neg x) := by rw [map_add, hp.output, add_zero]
    _ = _ := by rw [P.sum]

theorem input_functional (L : Dual ℂ E) : ∃ y, ∀ x, H.B (P.neg y) (P.pos x) = L (P.pos x) := by
  obtain ⟨y, hy⟩ := (H.B.toDual H.nondegenerate).surjective L
  refine ⟨y, fun x ↦ ?_⟩
  have h : H.B y (P.pos x) = L (P.pos x) := DFunLike.congr_fun hy _
  rw [← h]
  calc
    _ = H.B (P.pos y + P.neg y) (P.pos x) := by
      rw [LinearMap.BilinForm.add_left, hp.input, zero_add]
    _ = _ := by rw [P.sum]

theorem vector_span (i : ℕ) : Submodule.span ℂ (Set.range (P.vector H i)) = ⊤ := by
  let U := Submodule.span ℂ (Set.range (P.vector H i))
  have he : P.Grade i ≤ U.map (P.Grade i).subtype := by
    refine le_trans (side_span P.neg i).le (Submodule.span_le.mpr ?_)
    rintro _ ⟨L, rfl⟩
    obtain ⟨x, hx⟩ := output_functional hp L
    exact ⟨P.vector H i x, Submodule.subset_span (Set.mem_range_self x),
      funext fun y ↦ congrArg (· ^ i) (hx y)⟩
  refine top_unique fun p _ ↦ ?_
  obtain ⟨q, hq, h⟩ := he p.prop
  exact (show q = p from Subtype.ext h) ▸ hq

end BMSZ.Howe.Split
