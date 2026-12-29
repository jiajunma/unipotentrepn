import CombUnipotent.Theory.JAMSCharacter

/-! # Transport of cyclic relations and central elements along an algebra isomorphism -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem span_transport {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B)
    (S : Set A) (T : Set B) (h : ∀ a, a ∈ S ↔ e a ∈ T) (x : A) :
    x ∈ Submodule.span A S ↔ e x ∈ Submodule.span B T := by
  have map_span :
      ∀ {C D : Type} [Ring C] [Ring D] [Algebra ℂ C] [Algebra ℂ D]
        (f : C ≃ₐ[ℂ] D) (U : Set C) (V : Set D),
        (∀ a, a ∈ U → f a ∈ V) →
        ∀ {x : C}, x ∈ Submodule.span C U →
          f x ∈ Submodule.span D V := by
    intro C D _ _ _ _ f U V hUV x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        exact Submodule.subset_span (hUV y hy)
    | zero =>
        simpa using (Submodule.zero_mem (Submodule.span D V))
    | add y z _ _ hy hz =>
        simpa using (Submodule.add_mem (Submodule.span D V) hy hz)
    | smul a y _ hy =>
        rw [smul_eq_mul, map_mul]
        simpa only [smul_eq_mul] using
          (Submodule.smul_mem (Submodule.span D V) (f a) hy)
  constructor
  · intro hx
    exact map_span e S T (fun a ha => (h a).mp ha) hx
  · intro hx
    have hx' : e.symm (e x) ∈ Submodule.span A S :=
      map_span e.symm T S
        (fun b hb => (h (e.symm b)).mpr (by simpa using hb)) hx
    simpa using hx'

theorem center_transport {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B)
    (z : A) :
    z ∈ Subalgebra.center ℂ A ↔ e z ∈ Subalgebra.center ℂ B := by
  rw [Subalgebra.mem_center_iff, Subalgebra.mem_center_iff]
  constructor
  · intro h b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul]
    exact congrArg e (h a)
  · intro h a
    apply e.injective
    rw [map_mul, map_mul]
    exact h (e a)

theorem verma_scalar_zero {A : Type} [Ring A] [Algebra ℂ A] (I : Submodule A A) (hi : (1 : A) ∉ I)
    (z : A) (c : ℂ) (hz : z - algebraMap ℂ A c ∈ I) :
    z ∈ I ↔ c = 0 := by
  constructor
  · intro hzi
    by_contra hc
    have hmem : algebraMap ℂ A c ∈ I := by
      simpa only [sub_sub_cancel] using I.sub_mem hzi hz
    have h1 := I.smul_mem (algebraMap ℂ A c⁻¹) hmem
    rw [smul_eq_mul, ← map_mul, inv_mul_cancel₀ hc, map_one] at h1
    exact hi h1
  · intro hc
    simpa [hc] using hz

theorem span_image_generator {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A
    ≃ₐ[ℂ] B) (x : A) (c : ℂ) :
    e (x - algebraMap ℂ A c) = e x - algebraMap ℂ B c := by
  rw [map_sub, e.commutes]

theorem proper_relations {A : Type} [Ring A] [Algebra ℂ A] (I : Submodule A A) (hi : I ≠ ⊤) :
    (1 : A) ∉ I := by
  intro h1
  apply hi
  apply top_unique
  intro x hx
  simpa [smul_eq_mul] using I.smul_mem x h1

end BMSZ.Theory.Paper.JAMS.Family
