import CombUnipotent.Cartans.RealParameterFirstBound

/-! # Selecting the basis vectors of a single cell -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation Relation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

variable {J : Type} {r : J → G}

/-- Keep the coordinates specified by a basis embedding. -/
def extract (b : Basis I ℂ V) (c : Basis K ℂ W) (e : K ↪ I) : V →ₗ[ℂ] W :=
  b.constr ℂ fun i ↦ if h : ∃ k, e k = i then c h.choose else 0

theorem extract_off (e : K ↪ I) {i : I} (h : i ∉ Set.range e) :
    extract b c e (b i) = 0 := by
  change ¬ ∃ k, e k = i at h
  simp [extract,h]

theorem extract_on (e : K ↪ I) (k : K) : extract b c e (b (e k)) = c k := by
  have h : ∃ j, e j = e k := ⟨k,rfl⟩
  rw [extract,b.constr_basis]
  split
  · exact congrArg c (e.injective h.choose_spec)
  · contradiction

theorem extract_coord (e : K ↪ I) (k : K) (x : V) :
    c.repr (extract b c e x) k = b.repr x (e k) := by
  have h : c.coord k ∘ₗ extract b c e = b.coord (e k) := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply]
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [extract_on,Basis.coord_apply,Basis.coord_apply,c.repr_self_apply,b.repr_self_apply]
      simp
    · have hne : i ≠ e k := fun h' ↦ h ⟨k,h'.symm⟩
      rw [extract_off e h,map_zero,Basis.coord_apply,b.repr_self_apply]
      simp [hne]
  exact LinearMap.congr_fun h x

/-- The group action on a cell is prescribed only on generators, and only
at entries whose two indices belong to the cell. -/
structure Slice (r : J → G) (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (b : Basis I ℂ V) (c : Basis K ℂ W) where
  embedding : K ↪ I
  origin : K
  indices : Set.range embedding = cell ρ b (embedding origin)
  simple (j : J) (k l : K) :
    b.repr (ρ (r j) (b (embedding k))) (embedding l) = c.repr (τ (r j) (c k)) l

namespace Slice

variable (D : Slice r ρ τ b c)

def outer : Set I := {i | reach ρ b (D.embedding D.origin) i}

theorem mem (k : K) : D.embedding k ∈ D.outer :=
  (show D.embedding k ∈ cell ρ b (D.embedding D.origin) by rw [← D.indices]; exact ⟨k,rfl⟩).1

theorem back (k : K) : reach ρ b (D.embedding k) (D.embedding D.origin) :=
  (show D.embedding k ∈ cell ρ b (D.embedding D.origin) by rw [← D.indices]; exact ⟨k,rfl⟩).2

theorem no_return {i : I} (hi : i ∈ D.outer) (ho : i ∉ Set.range D.embedding)
    (g : G) (k : K) : b.repr (ρ g (b i)) (D.embedding k) = 0 := by
  by_contra h
  apply ho
  rw [D.indices]
  exact ⟨hi,ReflTransGen.trans (ReflTransGen.single ⟨g,h⟩) (D.back k)⟩

end Slice

end BMSZ.Counting.Continuation.Wall
