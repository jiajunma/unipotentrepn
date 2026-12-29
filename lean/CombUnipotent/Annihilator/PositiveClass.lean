import CombUnipotent.Annihilator.SimpleFamily

/-!
# Genuine classes in a simple basis

The cone of finite sums with nonnegative integer coefficients
determines the simple basis, including for infinite label sets.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {I J V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A finite sum of simple classes, with repetitions. -/
def Genuine (b : Basis I ℂ V) (x : V) : Prop := ∃ l : List I, x = (l.map b).sum

namespace Genuine
variable {b : Basis I ℂ V} {x y : V}

theorem single (i : I) : Genuine b (b i) := ⟨[i],by simp⟩

theorem zero : Genuine b 0 := ⟨[],rfl⟩

theorem add (hx : Genuine b x) (hy : Genuine b y) : Genuine b (x+y) := by
  obtain ⟨l,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨l++m,by simp⟩

theorem preserves {c : Basis J ℂ W} (f : V →ₗ[ℂ] W)
    (h : ∀ i, Genuine c (f (b i))) (hx : Genuine b x) : Genuine c (f x) := by
  obtain ⟨l,rfl⟩ := hx
  induction l with
  | nil => rw [List.map_nil,List.sum_nil,map_zero]; exact zero
  | cons i l ih => rw [List.map_cons,List.sum_cons,map_add]; exact (h i).add ih

theorem lift_labels (j : I → J) (l : List J) (h : ∀ y ∈ l, y ∈ Set.range j) :
    ∃ r : List I, r.map j = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨k,rfl⟩ := h i (List.mem_cons_self ..)
    obtain ⟨r,hr⟩ := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    exact ⟨k::r,by rw [List.map_cons,hr]⟩

/-- A basis sent to simple classes reflects positivity on its span. -/
theorem iff_of_hit (b : Basis I ℂ V) (c : Basis J ℂ W) (f : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (j : I → J) (h : ∀ i, f (b i) = c (j i))
    (x : V) : Genuine c (f x) ↔ Genuine b x := by
  refine ⟨?_,preserves f (fun i ↦ by rw [h]; exact single _)⟩
  rintro ⟨l,hl⟩
  have hs : f x ∈ basal c (Set.range j) := by
    rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul,h]
      exact Submodule.smul_mem _ _ (basic _ ⟨i,rfl⟩)
  obtain ⟨r,rfl⟩ := lift_labels j l fun y hy ↦
    (in_basal c _ _).mp hs y (by
      rw [hl,counted,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,List.count_pos_iff]
      exact hy)
  refine ⟨r,hf ?_⟩
  rw [hl,map_list_sum,List.map_map,List.map_map]
  simp only [Function.comp_def,h]

theorem length (b : Basis I ℂ V) (l : List I) :
    b.constr ℂ (fun _ ↦ (1 : ℂ)) (l.map b).sum = (l.length : ℂ) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,add_comm]

theorem atomic (i : I) (hx : Genuine b x) (hy : Genuine b y) (e : b i = x+y) :
    x = 0 ∨ y = 0 := by
  obtain ⟨l,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  have he := congrArg (b.constr ℂ (fun _ ↦ (1 : ℂ))) e
  rw [Basis.constr_basis,map_add,length,length] at he
  have h₁ : 1 = l.length + m.length := by exact_mod_cast he
  have h₂ : l.length = 0 ∨ m.length = 0 := by omega
  rcases h₂ with h₂|h₂ <;> simp [List.length_eq_zero_iff.mp h₂]

/-- Two positive changes of basis in opposite directions are permutations. -/
theorem simple (b : Basis I ℂ V) (c : Basis J ℂ V)
    (hc : ∀ i, Genuine c (b i)) (hb : ∀ j, Genuine b (c j)) (i : I) :
    ∃ j, b i = c j := by
  obtain ⟨l,hl⟩ := hc i
  cases l with
  | nil => exact False.elim (b.ne_zero i (by simpa using hl))
  | cons j l =>
    rw [List.map_cons,List.sum_cons] at hl
    have hh : Genuine b (l.map c).sum :=
      preserves (LinearMap.id (R := ℂ)) hb (show Genuine c _ from ⟨l,rfl⟩)
    have he := (atomic i (hb j) hh hl).resolve_left (c.ne_zero j)
    exact ⟨j,by rw [hl,he,add_zero]⟩

end Genuine
end BMSZ.Counting.Continuation.AV
