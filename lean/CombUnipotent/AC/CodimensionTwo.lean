import CombUnipotent.AC.BoundaryShapes
import CombUnipotent.AC.OrbitProjection

/-! # Codimension at least two for the full nilpotent boundary -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


variable {T : Set (Module.End ℂ V)} {d : ℕ}

/-- Take products of nonzero relations, using one for the empty family. -/
theorem finite_tests {ι : Type} (S : ι → Set (Module.End ℂ V)) (I : Finset ι)
    (hc : ∀ x ∈ T, ∃ i ∈ I, x ∈ S i) (hb : ∀ i ∈ I, TestBound (S i) d) :
    TestBound T d := by
  intro n f hf h
  by_contra hn
  have H (i) (hi : i ∈ I) : ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧
      ∀ x ∈ S i, MvPolynomial.eval (f x) p = 0 := by
    by_contra he
    apply hn
    apply hb i hi n f hf
    intro p hp
    by_contra hne
    exact he ⟨p,hne,hp⟩
  obtain ⟨p,hp,hz⟩ := union_relation S f I H
  exact hp (h p (fun x hx ↦ hz x (hc x hx)))

variable [FiniteDimensional ℂ V] {ys zs : DualPart}

theorem proper_drop (hy : (shape Q ys).Nonempty) (hz : ProperShape Q ys zs) :
    shapeDimension Q zs + 2 ≤ shapeDimension Q ys ∧
    TestBound (shape Q zs) (shapeDimension Q ys - 2) := by
  have h : shapeDimension Q zs < shapeDimension Q ys :=
    strict_drop Q ys hy _ hz.1 (fun _ hx ↦ (hz.2 hx).1)
      (Set.disjoint_left.mpr fun _ hx ↦ (hz.2 hx).2)
  have ht := (even_shape hy).1
  obtain ⟨hs,hp⟩ := even_shape hz.1
  have he : shapeDimension Q zs + 2 ≤ shapeDimension Q ys := by omega
  exact ⟨he,fun n f hf hd ↦ (hp n f hf hd).trans (by omega)⟩

theorem boundary_tests (hy : (shape Q ys).Nonempty) (h : T ⊆ shapeClosure Q ys \ shape Q ys) :
    TestBound T (shapeDimension Q ys - 2) :=
  finite_tests (shape Q) (boundaryShapes Q ys) (fun x hx ↦ (boundary_shapes hy x).mp (h hx))
    (fun _ hi ↦ (proper_drop hy (Finset.mem_filter.mp hi).2).2)

theorem boundary_codimension (hy : (shape Q ys).Nonempty)
    (h : T ⊆ shapeClosure Q ys \ shape Q ys) (hne : T.Nonempty) :
    dim (tracePoint Q '' T) + 2 ≤ shapeDimension Q ys := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨zs,hz,_⟩ := (boundary_shapes hy x).mp (h hx)
  have h₂ := (proper_drop hy (Finset.mem_filter.mp hz).2).1
  have hd := (boundary_tests hy h).dim_le (Q := Q)
  omega

/-- Issue 301. The polynomial test is valid even on an empty boundary.
A nonempty subset is needed for the untruncated dimension inequality. -/
def CodimensionTwo (Q : ClassicalSpace V) : Prop :=
  (∀ x ∈ Q.g, rankAt Q.g x % 2 = 0) ∧
  ∀ ys : DualPart, (shape Q ys).Nonempty →
    shapeDimension Q ys % 2 = 0 ∧
    (∀ zs, ProperShape Q ys zs → shapeDimension Q zs + 2 ≤ shapeDimension Q ys ∧
      TestBound (shape Q zs) (shapeDimension Q ys - 2)) ∧
    ∀ T ⊆ shapeClosure Q ys \ shape Q ys,
      TestBound T (shapeDimension Q ys - 2) ∧
      (T.Nonempty → dim (tracePoint Q '' T) + 2 ≤ shapeDimension Q ys)

theorem codimension_two (Q : ClassicalSpace V) : CodimensionTwo Q :=
  ⟨fun _ hx ↦ full_even hx,fun _ hy ↦ ⟨(even_shape hy).1,fun _ ↦ proper_drop hy,
    fun _ h ↦ ⟨boundary_tests hy h,boundary_codimension hy h⟩⟩⟩

end BMSZ.AC.Boundary
