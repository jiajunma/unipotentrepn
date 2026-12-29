import CombUnipotent.Howe.MixedKernel
import CombUnipotent.Howe.Trinomial

/-!
# Triangular decomposition of all compact intertwiners

For increasing degree every operator is a linear combination of
multiplications by a pure quadratic following an intertwiner with
smaller output. Equal degrees also allow the lifts of linear maps
on the first phase. This includes the bottom two grades.
-/

noncomputable section
namespace BMSZ.Howe
open Module
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {P : Split E}
  {H : ClassicalSpace E} {G : Set (End ℂ E)} {i j : ℕ}
  (s : P.Symmetry H G)

namespace Split.Symmetry

def Raised (T : P.Grade i →ₗ[ℂ] P.Grade j) : Prop :=
  ∃ d, d+2 = j ∧ ∃ q ∈ invariant G 2, ∃ F : P.Grade i →ₗ[ℂ] P.Grade d,
    s.Intertwines F ∧ ∀ f, (T f).val = (q ∘ P.neg) * (F f).val

def raisedSpan (i j : ℕ) :=
  Submodule.span ℂ {T : P.Grade i →ₗ[ℂ] P.Grade j | s.Raised T}

variable [FiniteDimensional ℂ E]

theorem raised_kernel (hj : 2 ≤ j) (q : E → ℂ) (hq : q ∈ invariant G 2) (f : E → ℂ)
    (hf : f ∈ P.fixedGrade G i (j-2)) :
    (q ∘ P.neg) * f ∈ (s.raisedSpan i j).map (P.kernel H i j) := by
  obtain ⟨F, hF, rfl⟩ := s.kernel_preimage hf
  let T : P.Grade i →ₗ[ℂ] P.Grade j := {
    toFun x := ⟨(q ∘ P.neg) * (F x).val, by
      have e : (q ∘ P.neg) * (F x).val ∈ side P.neg 2 * side P.neg (j-2) :=
        Submodule.mul_mem_mul (homogeneous_comp hq.1 _) (F x).prop
      rw [side_mul, Nat.add_sub_of_le hj] at e
      exact e⟩
    map_add' x y := Subtype.ext (by rw [map_add]; exact mul_add (q ∘ P.neg) (F x).val (F y).val)
    map_smul' c x := Subtype.ext (by rw [map_smul]; exact mul_smul_comm c (q ∘ P.neg) (F x).val) }
  have h : s.Raised T := ⟨j-2, Nat.sub_add_cancel hj, q, hq, F, hF, fun _ ↦ rfl⟩
  exact ⟨T, Submodule.subset_span h, rfl⟩

end Split.Symmetry

variable [FiniteDimensional ℂ E] (hG : QuadraticInvariants G)

include hG

theorem triangular_raise (hij : i < j) (T : P.Grade i →ₗ[ℂ] P.Grade j)
    (hT : s.Intertwines T) : T ∈ s.raisedSpan i j := by
  have h := P.select_kernel (i := i) (j := j) s.stable hij.le
    (s.raised_kernel (i := i) (j := j)) (fun h ↦ (hij.ne h).elim) hG
  obtain ⟨U, hU, he⟩ := h ((s.intertwines_iff T).mp hT)
  exact (Split.kernel_injective s.paired i j he) ▸ hU

theorem triangular_equal (T : End ℂ (P.Grade i)) (hT : s.Intertwines T) :
    T ∈ s.raisedSpan i i ⊔ Submodule.span ℂ {U | P.MixedLift H G (i := i) U} := by
  let S := s.raisedSpan i i ⊔ Submodule.span ℂ {U | P.MixedLift H G (i := i) U}
  have h : P.fixedGrade G i i ≤ S.map (P.kernel H i i) := by
    refine P.select_kernel s.stable le_rfl ?_ ?_ hG
    · intro hi q hq f hf
      exact Submodule.map_mono (show s.raisedSpan i i ≤ S from le_sup_left)
        (s.raised_kernel hi q hq f hf)
    intro _ q hq
    obtain ⟨U, hu, _, he⟩ := s.mixed_power hq i
    exact ⟨U, Submodule.mem_sup_right (Submodule.subset_span hu), he⟩
  obtain ⟨U, hU, he⟩ := h ((s.intertwines_iff T).mp hT)
  exact (Split.kernel_injective s.paired i i he) ▸ hU

end BMSZ.Howe
