import CombUnipotent.Analysis.IntegralCycleProject

/-! # Simultaneous orthogonal row probes on a fixed graded nilpotent -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x : Module.End ℂ V} {a b : ℂ} {m n : ℕ}
  {g h : V ≃ₗ[ℂ] V} {A : Submodule ℂ V} {v w : V}

open scoped Classical

def RowActive (C : ClassicalSpace V) (x : Module.End ℂ V) (i : ℕ × ℂ) :=
  C.d = (-1:ℂ)^i.1 ∧ C.ε = (-1:ℂ)^i.1 ∧ (i.2 = 1 ∨ i.2 = -1) ∧
    0 < finrank ℂ (C.kernelEndPiece x i.1 i.2)

variable {R : Finset (ℕ × ℂ)} {t : ℕ × ℂ → (V ≃ₗ[ℂ] V)} {i : ℕ × ℂ}

/-- Each row reflection comes from a single nondegenerate string.
The same choices work for every representation of the stabilizer. -/
structure Joint (C : ClassicalSpace V) (x : Module.End ℂ V)
    (R : Finset (ℕ × ℂ)) (t : ℕ × ℂ → (V ≃ₗ[ℂ] V)) : Prop where
  head : ∀ i ∈ R, ∃ v, StringHead C x i.1 i.2 v ∧ Reflection (stringSpan x v) C (t i)
  commute : ∀ i ∈ R, ∀ j ∈ R, ∀ v, t i (t j v) = t j (t i v)

namespace Joint

variable (d : Joint C x R t)
include d

theorem select (h : i ∉ R) (q : StringHead C x i.1 i.2 v) :
    ∃ w, StringHead C x i.1 i.2 w ∧ ∀ j ∈ R, t j w = w := by
  induction R using Finset.induction_on with
  | empty => exact ⟨v,q,by simp⟩
  | @insert j R hj ih =>
    have he : Joint C x R t :=
      ⟨fun k hk ↦ d.head k (Finset.mem_insert_of_mem hk),
        fun k hk l hl ↦ d.commute k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)⟩
    have hi : i ≠ j ∧ i ∉ R := by simpa using h
    obtain ⟨w,hw,hf⟩ := ih he hi.2
    obtain ⟨z,hz,hr⟩ := d.head j (Finset.mem_insert_self _ _)
    refine ⟨_,hz.project hw hr (fun e ↦ hi.1 (Prod.ext e.1 e.2)),?_⟩
    intro k hk
    rw [map_add]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [hr.twice,add_comm]
    rw [d.commute k (Finset.mem_insert_of_mem hk) j (Finset.mem_insert_self _ _),hf k hk]

theorem insert (hn : IsNilpotent x) (hi : i ∉ R) (p : StringHead C x i.1 i.2 v) :
    ∃ t', Joint C x (insert i R) t' := by
  obtain ⟨w,hw,hf⟩ := d.select hi p
  obtain ⟨g,hg⟩ := reflection_exists hw.stable (hw.isCompl hn)
  let t' := Function.update t i g
  have ti : t' i = g := Function.update_self ..
  have tk (k) (hk : k ∈ R) : t' k = t k :=
    Function.update_of_ne (show k ≠ i from fun e ↦ hi (e ▸ hk)) _ _
  have co (k) (hk : k ∈ R) (z : V) : g (t k z) = t k (g z) := by
    obtain ⟨u,hu,hr⟩ := d.head k hk
    exact hg.commute hr.compact
      (fixes_string (hr.central hu.tangent (string_stable x u)) (hf k hk)) z
  refine ⟨t',?_,?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [ti]; exact ⟨w,hw,hg⟩
    rw [tk k hk]; exact d.head k hk
  intro k hk l hl z
  rcases Finset.mem_insert.mp hk with rfl|hk'
  · rcases Finset.mem_insert.mp hl with rfl|hl'
    · rfl
    rw [ti,tk _ hl',co _ hl']
  rcases Finset.mem_insert.mp hl with rfl|hl'
  · rw [ti,tk _ hk',co _ hk']
  rw [tk k hk',tk l hl',d.commute _ hk' _ hl']

end Joint

end BMSZ.ClassicalSpace.PolarOrbit
