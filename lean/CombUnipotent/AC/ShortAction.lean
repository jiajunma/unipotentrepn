import CombUnipotent.AC.OrthogonalThird
import CombUnipotent.AC.RepeatedLetter

/-! # Repeated adjoint actions in the entire filtered enveloping algebra -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {Q : ClassicalSpace V}

open AV UniversalEnvelopingAlgebra

/-- Right commutator, matching the order in `AV.iter`. -/
def dif {R : Type} [Ring R] (x y : R) : R := y*x - x*y

theorem fifth {R : Type} [Ring R] {x : R} (hx : x^3 = 0) (y : R) :
    dif x (dif x (dif x (dif x (dif x y)))) = 0 := by
  have he : x * (x*x) = 0 := by simpa only [pow_succ',pow_zero,mul_one] using hx
  have hf (z : R) : x * (x * (x * z)) = 0 := by
    rw [← mul_assoc,← mul_assoc,← pow_two,← pow_succ,hx,zero_mul]
  simp only [dif,sub_mul,mul_sub,mul_assoc,he,hf,zero_mul,mul_zero,sub_zero]

theorem fifth_lie {x : matrixLie Q} (hx : x ∈ short Q) (y : matrixLie Q) :
    ⁅⁅⁅⁅⁅y,x⁆,x⁆,x⁆,x⁆,x⁆ = 0 := by
  rcases hx with h|h
  · apply Subtype.ext
    exact fifth h y.val
  rw [← lie_skew y x,h,neg_zero,zero_lie,zero_lie,zero_lie,zero_lie]

theorem generator_bound {x : matrixLie Q} (hx : x ∈ short Q) (y : matrixLie Q) :
    IterDegree.Bound (fun _ : Unit ↦ ι ℂ x) (ι ℂ y) 4 := by
  have hb (z : matrixLie Q) : ι ℂ z * ι ℂ x - ι ℂ x * ι ℂ z = ι ℂ ⁅z,x⁆ :=
    ((LieHom.map_lie (ι ℂ) z x).trans (LieRing.of_associative_ring_bracket _ _)).symm
  intro l hl
  match l with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at hl
  | _ :: _ :: _ :: _ :: _ :: l =>
    rw [iter,hb,iter,hb,iter,hb,iter,hb,iter,hb,fifth_lie hx,map_zero,IterDegree.zero]

theorem filtered_bound [FiniteDimensional ℂ V] {x : matrixLie Q} (hx : x ∈ short Q)
    (k : ℕ) (u : algebra Q) (hu : u ∈ (pbw Q).V ^ k) :
    IterDegree.Bound (fun _ : Unit ↦ ι ℂ x) u (4*k) :=
  IterDegree.filtered (AV.enveloping (matrixLie Q)) 4 (generator_bound hx) k u hu

def letters {r : ℕ} (f : Fin r → matrixLie Q) (i : Fin r) : algebra Q := ι ℂ (f i)

theorem spans_letters {r : ℕ} {f : Fin r → matrixLie Q}
    (hf : Submodule.span ℂ (Set.range f) = ⊤) (x : matrixLie Q) :
    ι ℂ x ∈ Submodule.span ℂ (Set.range (letters f)) := by
  have h : x ∈ Submodule.span ℂ (Set.range f) := by rw [hf]; exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

theorem lie_letters {r : ℕ} {f : Fin r → matrixLie Q}
    (hf : Submodule.span ℂ (Set.range f) = ⊤) : bracketed (letters f) := by
  intro i j
  have h := spans_letters hf ⁅f i,f j⁆
  rw [LieHom.map_lie,LieRing.of_associative_ring_bracket] at h
  exact h

end BMSZ.AC.Growth
