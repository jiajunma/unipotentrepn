import CombUnipotent.Howe.MatrixAction

/-!
# Homogeneous polynomial functions on algebraic models

Use powers of the algebraic dual so the definition applies before
choosing a norm. With a Hermitian structure in finite dimension this
recovers the Fischer space. Thus a classical space supplies the norm
internally when applying the matrix invariant theorem.
-/

noncomputable section
namespace BMSZ.Howe
open Module ClassicalSpace

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def homogeneous (E : Type*) [AddCommGroup E] [Module ℂ E] (d : ℕ) :
    Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ (Set.range fun L : Dual ℂ E ↦ fun z ↦ L z ^ d)

def invariant (G : Set (End ℂ E)) (d : ℕ) : Submodule ℂ (E → ℂ) where
  carrier := {f | f ∈ homogeneous E d ∧ ∀ g ∈ G, ∀ z, f (g z) = f z}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ ↦ rfl⟩
  add_mem' := fun ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, fun g hg z ↦ by
    rw [Pi.add_apply, Pi.add_apply, ha.2 g hg, hb.2 g hg]⟩
  smul_mem' := fun c _ ha ↦ ⟨Submodule.smul_mem _ c ha.1, fun g hg z ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, ha.2 g hg]⟩

def QuadraticInvariants (G : Set (End ℂ E)) : Prop :=
  (∀ n : ℕ, invariant G (2*n) = (invariant G 2) ^ n) ∧
    ∀ d : ℕ, Odd d → invariant G d = ⊥

section Hilbert
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem homogeneous_eq_fischer (d : ℕ) : homogeneous F d = Fischer.space F d := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨L, rfl⟩
    exact Fischer.dual_power L
  rintro _ ⟨v, rfl⟩
  exact Submodule.subset_span ⟨(InnerProductSpace.toDualMap ℂ F v).toLinearMap, rfl⟩

theorem invariant_eq_fixed (G : Set (End ℂ F)) (d : ℕ) :
    invariant G d = Fischer.fixed G d := by
  ext f
  change (f ∈ homogeneous F d ∧ _) ↔ (f ∈ Fischer.space F d ∧ _)
  rw [homogeneous_eq_fischer]

end Hilbert

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ E] (C : ClassicalSpace V) (H : ClassicalSpace E)

theorem matrix_invariants (X : C.compactMatrices →ₗ[ℝ] End ℂ E)
    (h1 : X C.compactIdentity = 1)
    (hm : ∀ a b, X (matrixProd a b) = X a * X b)
    (ha : ∀ a x y, H.h (X a x) y = H.h x (X (matrixStar a) y)) :
    QuadraticInvariants (Set.range fun k : C.compactGroup ↦ X (compactElement k)) := by
  let _ : NormedAddCommGroup E := H.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ E := InnerProductSpace.ofCore H.polarInner.toCore
  let M : C.MatrixAction E := ⟨X, h1, hm, fun a x y ↦ by
    change H.h y (X a x) = H.h (X (matrixStar a) y) x
    rw [← H.h_conj (X a x), ha, H.h_conj]⟩
  change QuadraticInvariants M.image
  unfold QuadraticInvariants
  simp_rw [invariant_eq_fixed]
  exact M.invariants

end BMSZ.Howe
