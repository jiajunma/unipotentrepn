import CombUnipotent.CountingProof.CartanFrame

/-! # Real conjugation and all imaginary roots of the paired quaternionic Cartan -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

open Module ClassicalSpace Orbit Orbit.Orientation
open scoped ComplexConjugate

namespace Quaternionic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {k : ℕ} {u : Witt k V}

def bar (a : Doubled I → ℂ) (p : Doubled I) := conj (a (p.1,!p.2))

theorem entry_bar (a : Doubled (Fin k) → ℂ) (i : Fin k ⊕ Fin k) (b : Bool) :
    entry (bar a) (i,!b) = conj (entry a (i,b)) := by
  cases i <;> simp [bar,entry]

theorem diag_conj (h : paired C u) (a : Doubled (Fin k) → ℂ) :
    C.sigma (diag u a) = diag u (bar a) := by
  have he : C.J.comp (diag u a) = (diag u (bar a)).comp C.J := by
    apply u.ext
    intro i
    obtain ⟨⟨j,b⟩,rfl⟩ := (order k).surjective i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,diag_apply,map_smulₛₗ,h,map_smul,diag_apply,
      entry_bar,smul_comm]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  rw [C.sigma_J]
  exact LinearMap.congr_fun he y

theorem diag_inj (u : Witt k V) : Function.Injective (diag u) := by
  intro a b he
  funext ⟨i,c⟩
  have h := LinearMap.congr_fun he (u (order k (.inl i,c)))
  rw [diag_apply,diag_apply] at h
  exact smul_left_injective ℂ (u.ne_zero _) h

theorem real_iff (h : paired C u) (a : Doubled (Fin k) → ℂ) :
    C.IsReal (diag u a) ↔ ∀ i, a (i,true) = conj (a (i,false)) := by
  rw [← C.sigma_eq_iff,diag_conj h,(diag_inj u).eq_iff]
  constructor
  · intro h i
    exact congrFun h.symm (i,true)
  intro he
  funext ⟨i,b⟩
  cases b <;> simp [bar,he]

/-- In type D every root up to sign is a sum or difference of
two distinct coordinate functionals. The Boolean selects the sum. -/
def rootVal (x y : Doubled I) (plus : Bool) (a : Doubled I → ℂ) :=
  a x + (if plus then a y else -a y)

def Imaginary (r : (Doubled I → ℂ) → ℂ) : Prop := ∀ a, conj (r (bar a)) = -r a

theorem imaginary (x y : Doubled I) (plus : Bool) (hne : x ≠ y) :
    Imaginary (rootVal x y plus) ↔ x.1 = y.1 ∧ plus = false := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  constructor
  · intro h
    have hm := h (fun _ ↦ 1)
    cases plus
    · by_contra hn
      have hij : i ≠ j := by simpa using hn
      have hp := h (fun z ↦ if z = (i,!b) then 1 else 0)
      cases b <;> simp [rootVal,bar,hij.symm] at hp
    · simp only [rootVal,bar,↓reduceIte,map_one,map_add] at hm
      norm_num at hm
  · rintro ⟨he,rfl⟩ a
    change i = j at he
    subst j
    cases b <;> cases c <;> simp [rootVal,bar] at *

end Quaternionic

end BMSZ.Counting.Paired
