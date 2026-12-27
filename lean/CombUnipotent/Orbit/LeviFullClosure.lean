import CombUnipotent.Orbit.LeviClosure

/-! # Saturation by the full orthogonal group keeps both components -/

noncomputable section
namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {A : Set (Module.End ℂ V)} {T : Module.End ℂ V}

def allConjugates (C : ClassicalSpace V) (A : Set (Module.End ℂ V)) :=
  {Y | ∃ X ∈ A, ∃ f ∈ C.isometryGroup, Y = f.conj X}

def fullClosure (C : ClassicalSpace V) (A : Set (Module.End ℂ V)) :=
  @closure _ (Zariski.topology (Module.End ℂ V)) (allConjugates C A)

def shape (C : ClassicalSpace V) (xs : DualPart) :=
  {Y | Y ∈ C.g ∧ HasColumns Y xs}

def shapeClosure (C : ClassicalSpace V) (xs : DualPart) :=
  @closure _ (Zariski.topology (Module.End ℂ V)) (shape C xs)

theorem shape_conjugate [FiniteDimensional ℂ V] {xs : DualPart} (ht : T ∈ shape C xs)
    {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.isometryGroup) : f.conj T ∈ shape C xs := by
  refine ⟨?_,ht.2.conj f⟩
  intro x y
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  have he (t) : f.conj T (f t) = f (T t) := by simp
  rw [he,he,hf,hf]
  exact ht.1 x y

theorem DenseOrbit.meets (h : DenseOrbit C T A) : ∃ X ∈ A, SpecialOrbit C T X := by
  obtain ⟨x,hx⟩ := h.1
  let := Zariski.topology (Module.End ℂ V)
  obtain ⟨X,_,hX⟩ := mem_closure_iff.mp (h.2.2 hx) Set.univ isOpen_univ (Set.mem_univ _)
  exact ⟨X,hX⟩

variable [FiniteDimensional ℂ V]

/-- The saturation for the full group is the closure of the entire
Jordan stratum, even when this stratum splits under the special group. -/
theorem DenseOrbit.full {xs : DualPart} (h : DenseOrbit C T A)
    (ht : T ∈ C.g) (hc : HasColumns T xs) :
    fullClosure C A = shapeClosure C xs := by
  let := Zariski.topology (Module.End ℂ V)
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨X,hX,f,hf,rfl⟩
    have hk : Continuous f.conj := Zariski.continuous_linear f.conj.toLinearMap
    have hU : {U | U ∈ A ∧ SpecialOrbit C T U} ⊆ f.conj ⁻¹' shapeClosure C xs :=
      fun _ hU ↦ subset_closure (shape_conjugate ⟨hU.2.skew ht,hU.2.columns hc⟩ hf)
    exact closure_minimal hU (isClosed_closure.preimage hk) (h.2.2 hX)
  · obtain ⟨X,hX,ho⟩ := h.meets
    apply closure_mono
    rintro Y ⟨hy,hc'⟩
    obtain ⟨f,hf,he⟩ := (nilpotent_isometry rfl (ho.skew ht) hy (ho.columns hc)).mpr hc'
    refine ⟨X,hX,f,hf,?_⟩
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    simp [he]

end BMSZ.Orbit.Levi
