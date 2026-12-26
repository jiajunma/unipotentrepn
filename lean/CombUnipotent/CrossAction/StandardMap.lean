import CombUnipotent.CrossAction.StarredProduct
import CombUnipotent.Continuation.Join

/-! # The linear map on standard coherent families in (6.26) -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G H V W A C : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {b : Basis A ℂ V} {t : Basis C ℂ W} {m : A → C}

def extend (b : Basis A ℂ V) (t : Basis C ℂ W) (m : A → C) : V →ₗ[ℂ] W :=
  b.constr ℂ (t ∘ m)

theorem extend_apply (i : A) : extend b t m (b i) = t (m i) :=
  b.constr_basis ℂ _ _

theorem extend_injective (b : Basis A ℂ V) (t : Basis C ℂ W)
    (hi : Function.Injective m) : Function.Injective (extend b t m) := by
  let r : C → V := fun j ↦ if h : ∃ i, m i = j then b h.choose else 0
  have he : (t.constr ℂ r).comp (extend b t m) = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,extend_apply,t.constr_basis,LinearMap.id_apply]
    have h : ∃ x, m x = m i := ⟨i,rfl⟩
    exact (dite_eq_left h).trans (congrArg b (hi h.choose_spec))
  exact Function.LeftInverse.injective (f := extend b t m) (g := t.constr ℂ r)
    (fun v ↦ LinearMap.congr_fun he v)

theorem extend_bijective (b : Basis A ℂ V) (t : Basis C ℂ W) (hi : Function.Bijective m) :
    Function.Bijective (extend b t m) := by
  let e := Equiv.ofBijective m hi
  have he : (extend b t m).comp (extend t b e.symm) = LinearMap.id := by
    apply t.ext
    intro i
    rw [LinearMap.comp_apply,extend_apply,extend_apply,LinearMap.id_apply]
    exact congrArg t (e.apply_symm_apply i)
  exact ⟨extend_injective b t hi.1,fun w ↦ ⟨_,LinearMap.congr_fun he w⟩⟩

/-- The source column agrees on the matched indices and the target
column vanishes elsewhere. -/
def Column (b : Basis A ℂ V) (t : Basis C ℂ W) (m : A → C) (x : V) (y : W) : Prop :=
  (∀ a, t.repr y (m a) = b.repr x a) ∧ ∀ c ∉ Set.range m, t.repr y c = 0

theorem Column.map [Finite A] [Finite C] {x : V} {y : W} (h : Column b t m x y)
    (hi : Function.Injective m) : extend b t m x = y := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite C
  calc
    _ = ∑ a, b.repr x a • t (m a) := by
      conv => lhs; rw [← b.sum_repr x]
      simp only [map_sum,map_smul,extend_apply]
    _ = ∑ c, t.repr y c • t c := Fintype.sum_of_injective m hi _ _
      (fun c hc ↦ by rw [h.2 c hc,zero_smul]) (fun a ↦ by rw [h.1])
    _ = _ := t.sum_repr y

end BMSZ.Counting.CrossAction
