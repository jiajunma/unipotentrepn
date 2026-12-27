import CombUnipotent.Analysis.IntegralCycleJoint
import CombUnipotent.Analysis.IntegralMarkOrbitExistence

/-! # A complete set of commuting determinant probes and their lifts -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x : Module.End ℂ V} {a b : ℂ} {m n : ℕ}
  {g h : V ≃ₗ[ℂ] V} {A : Submodule ℂ V} {v w : V}

open scoped Classical
variable {G : Type*} [Group G] {s : Cover G C}

theorem row_finite (C : ClassicalSpace V) (hn : IsNilpotent x) :
    {i | RowActive C x i}.Finite := by
  obtain ⟨n,hn⟩ := hn
  refine (Set.finite_Iio n |>.prod (Set.finite_singleton (1:ℂ) |>.insert (-1))).subset ?_
  rintro ⟨m,a⟩ ⟨hd,he,hs,h⟩
  refine ⟨?_,hs.symm⟩
  change m < n
  by_contra! hl
  have hz := Graded.vacant (C := C) (pow_eq_zero_of_le hl hn) a
  exact (Nat.ne_of_gt h) hz

theorem joint_exists (hx : x ∈ C.p) (hn : IsNilpotent x)
    (R : Finset (ℕ × ℂ)) (h : ∀ i ∈ R, RowActive C x i) : ∃ t, Joint C x R t := by
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1,by constructor <;> simp⟩
  | @insert i R hi ih =>
    obtain ⟨t,ht⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    obtain ⟨hd,he,hs,hf⟩ := h i (Finset.mem_insert_self _ _)
    have hb : i.2*i.2 = 1 := by rcases hs with k|k <;> simp [k]
    obtain ⟨v,hv,hu,hw⟩ := primitive_witness hd he hx hb hf
    exact ht.insert hn hi (v := v) ⟨hx,hv,hu,hw⟩

/-- Only the images of the lifts need commute or square to one. -/
structure RowTests (s : Cover G C) (x : Module.End ℂ V) where
  rows : Finset (ℕ × ℂ)
  active : ∀ i, i ∈ rows ↔ RowActive C x i
  lift : rows → G
  probe : ∀ i : rows, Probe C x (s.rep (lift i)) i.val.1 i.val.2
  square : ∀ i, s.rep (lift i * lift i) = s.rep 1
  commute : ∀ i j, s.rep (lift i * lift j) = s.rep (lift j * lift i)

theorem row_tests (s : Cover G C) (hx : x ∈ C.p) (hn : IsNilpotent x) :
    Nonempty (RowTests s x) := by
  let R := (row_finite C hn).toFinset
  have ha (i) : i ∈ R ↔ RowActive C x i := Set.Finite.mem_toFinset _
  obtain ⟨t,h⟩ := joint_exists hx hn R (fun i hi ↦ (ha i).mp hi)
  have hs (i : R) : t i ∈ C.complexK := by
    obtain ⟨_,_,hr⟩ := h.head i i.prop
    exact hr.compact
  choose l hl using fun i : R ↦ s.onto (t i) (hs i)
  refine ⟨R,ha,l,?_,?_,?_⟩
  · intro i
    rw [hl]
    obtain ⟨v,hv,hr⟩ := h.head i i.prop
    exact hv.probe ((ha _).mp i.prop).2.2.1 hr
  · intro i
    rw [map_mul,hl,map_one]
    obtain ⟨v,hv,hr⟩ := h.head i i.prop
    exact LinearEquiv.ext hr.twice
  intro i j
  rw [map_mul,map_mul,hl,hl]
  exact LinearEquiv.ext (h.commute _ i.prop _ j.prop)

end BMSZ.ClassicalSpace.PolarOrbit
