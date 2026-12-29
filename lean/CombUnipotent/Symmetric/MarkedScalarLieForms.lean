import CombUnipotent.Symmetric.MarkedFieldCoefficient

/-! # Scalar tests for constructing a complex Lie representation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open BMSZ.Counting.Symmetric.Marked.Cartan
attribute [local instance 100] LieRing.ofAssociativeRing

theorem coefficient_vector_add {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U) (X : A.lie) (u v : U) (L : Dual ℂ U) {z w : ℂ}
    (hu : A.Differential X (fun g ↦ L (ρ g u)) z) (hv : A.Differential X (fun g ↦ L (ρ g v)) w) :
    A.Differential X (fun g ↦ L (ρ g (u + v))) (z + w) := by
  simp only [map_add]
  exact complex_differential_add X hu hv

theorem coefficient_vector_scale {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U) (X : A.lie) (v : U) (L : Dual ℂ U) (c : ℂ) {z : ℂ}
    (hv : A.Differential X (fun g ↦ L (ρ g v)) z) :
    A.Differential X (fun g ↦ L (ρ g (c • v))) (c * z) := by
  simpa only [map_smul, smul_eq_mul] using complex_differential_scale X c hv

theorem coefficient_dual_add {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U) (X : A.lie) (v : U) (L K : Dual ℂ U) {z w : ℂ}
    (hL : A.Differential X (fun g ↦ L (ρ g v)) z) (hK : A.Differential X (fun g ↦ K (ρ g v)) w) :
    A.Differential X (fun g ↦ (L + K) (ρ g v)) (z + w) := by exact complex_differential_add X hL hK

theorem coefficient_dual_scale {A : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ A.G U) (X : A.lie) (v : U) (L : Dual ℂ U) (c : ℂ) {z : ℂ}
    (hL : A.Differential X (fun g ↦ L (ρ g v)) z) :
    A.Differential X (fun g ↦ (c • L) (ρ g v)) (c * z) := by
  simpa using complex_differential_scale X c hL

theorem complex_dual_representable {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (f : Dual ℂ U → ℂ) (ha : ∀ L K, f (L + K) = f L + f K)
    (hs : ∀ (c : ℂ) L, f (c • L) = c * f L) :
    ∃ v : U, ∀ L : Dual ℂ U, L v = f L := by
  let P : Dual ℂ (Dual ℂ U) :=
    { toFun := f
      map_add' := ha
      map_smul' := hs }
  exact ⟨(Module.evalEquiv ℂ U).symm P, fun L ↦ Module.apply_evalEquiv_symm_apply ℂ U L P⟩

theorem vector_dual_eq {U : Type} [AddCommGroup U] [Module ℂ U] (u v : U)
    (h : ∀ L : Dual ℂ U, L u = L v) :
    u = v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, h L, sub_self]

theorem surjective_action_bracket {A : SmoothGroup} {D : LieData} {U : Type} [AddCommGroup U]
    [Module ℂ U] (p : LieData.RealMap A D) (hp : Function.Surjective p.map)
    (ρ : Representation ℂ A.G U) (r : D.L →ₗ[ℂ] End ℂ U)
    (h : DerivedCoefficients ρ (fun X ↦ r (p.map X))) (Z W : D.L) :
    r ⁅Z, W⁆ = ⁅r Z, r W⁆ := by
  obtain ⟨X, rfl⟩ := hp Z
  obtain ⟨Y, rfl⟩ := hp W
  rw [← p.bracket X Y, Ring.lie_def]
  exact derived_bracket ρ (fun X ↦ r (p.map X)) h X Y

theorem complex_derived_unique {A : SmoothGroup} {D : LieData} {U : Type} [AddCommGroup U]
    [Module ℂ U] (p : LieData.RealMap A D) (hp : Function.Surjective p.map)
    (ρ : Representation ℂ A.G U) (r s : D.L →ₗ⁅ℂ⁆ End ℂ U)
    (hr : DerivedCoefficients ρ (fun X ↦ r (p.map X)))
    (hs : DerivedCoefficients ρ (fun X ↦ s (p.map X))) :
    r = s := by
  apply DFunLike.ext
  intro Z
  obtain ⟨X, rfl⟩ := hp Z
  apply operator_dual_eq
  intro v L
  exact complex_differential_unique (hr X v L) (hs X v L)

end BMSZ.Counting.Symmetric.Marked.Cartan
