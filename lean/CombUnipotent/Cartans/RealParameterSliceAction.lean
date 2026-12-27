import CombUnipotent.Cartans.RealParameterSlice

/-! # Recovering the full cell action from the simple reflection matrices -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

variable {J : Type} {r : J → G}

namespace Slice

variable (D : Slice r ρ τ b c)


theorem stable (g : G) : ∀ x ∈ basal b D.outer, ρ g x ∈ basal b D.outer :=
  generated (D.embedding D.origin) g

abbrev project : V →ₗ[ℂ] W := extract b c D.embedding

theorem on (k : K) : D.project (b (D.embedding k)) = c k := extract_on _ _

theorem on_basis (j : J) (i : I) (hi : i ∈ D.outer) :
    D.project (ρ (r j) (b i)) = τ (r j) (D.project (b i)) := by
  by_cases h : i ∈ Set.range D.embedding
  · obtain ⟨k,rfl⟩ := h
    rw [D.on]
    apply c.ext_elem
    intro l
    rw [project,extract_coord]
    exact D.simple j k l
  · rw [project,extract_off _ h,map_zero]
    apply c.ext_elem
    intro l
    rw [extract_coord,D.no_return hi h,map_zero]
    rfl

def Commutes (g : G) : Prop :=
  ∀ x ∈ basal b D.outer, D.project (ρ g x) = τ g (D.project x)

theorem generator (j : J) : D.Commutes (r j) := by
  intro x hx
  change x ∈ Submodule.span ℂ (b '' D.outer) at hx
  induction hx using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,hi,rfl⟩ := hi
    exact D.on_basis j i hi
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | smul a _ _ h => rw [map_smul,map_smul,h,map_smul,map_smul]

variable [Finite G] (hr : Subgroup.closure (Set.range r) = ⊤)
include hr

theorem commutes (g : G) : D.Commutes g := by
  refine BMSZ.Counting.Cartans.OrbitTable.generators_induction hr D.Commutes ?_ ?_ ?_ g
  · rintro _ ⟨j,rfl⟩
    exact D.generator j
  · intro x _
    rw [map_one,map_one]
    rfl
  · intro g h hg hh x hx
    rw [map_mul,map_mul]
    change D.project (ρ g (ρ h x)) = τ g (τ h (D.project x))
    rw [hg _ (D.stable h x hx),hh _ hx]

theorem entry (g : G) (k l : K) :
    b.repr (ρ g (b (D.embedding k))) (D.embedding l) = c.repr (τ g (c k)) l := by
  rw [← extract_coord (c := c),← D.on k,← D.commutes hr g _ (basic b (D.mem k))]

end Slice

end BMSZ.Counting.Continuation.Wall
