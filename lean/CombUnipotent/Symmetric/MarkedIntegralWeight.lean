import CombUnipotent.Symmetric.MarkedFlagWeyl

/-! # The lattice of (6.9) as an intermediate lattice for the actual coroots -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Equiv BMSZ.Counting.Continuation.AV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n)

def integralWeight : (Fin n → ℤ) →+ (flag B a).Weight where
  toFun w := numberedWeight B a (fun i ↦ (w i : ℂ))
  map_zero' := by
    change numberedWeight B a (fun i ↦ ((0 : Fin n → ℤ) i : ℂ)) = 0
    rw [show (fun i ↦ ((0 : Fin n → ℤ) i : ℂ)) = 0 from by funext i; simp, map_zero]
  map_add' v w := by
    change numberedWeight B a (fun i ↦ ((v + w) i : ℂ)) = numberedWeight B a _ + numberedWeight B a _
    rw [← map_add]
    congr 1
    funext i
    simp

theorem integralWeight_apply (w : Fin n → ℤ) :
    integralWeight B a w = numberedWeight B a (fun i ↦ (w i : ℂ)) := rfl

theorem integralWeight_injective : Function.Injective (integralWeight B a) := by
  intro v w h
  rw [integralWeight_apply, integralWeight_apply] at h
  funext i
  exact Int.cast_injective (α := ℂ) (congrFun ((numberedWeight B a).injective h) i)

theorem integralWeight_root (i j : Fin n) :
    integralWeight B a (rootEntry (a i) (a j)) = root B i j := by
  apply weight_ext B
  intro k
  rw [integralWeight_apply, numberedWeight_axis, root_apply, coordinate_axis, coordinate_axis]
  simp [rootEntry]

theorem integralWeight_coroot (w : Fin n → ℤ) (i j : Fin n) :
    integralWeight B a w (dualRoot B i j) = ((w (a i) - w (a j) : ℤ) : ℂ) := by
  rw [Int.cast_sub]
  exact numberedWeight_coroot B a (fun i ↦ (w i : ℂ)) i j

theorem weyl_integralWeight (g : S n) (w : Fin n → ℤ) :
    (weylEquiv B a g).val (integralWeight B a w) = integralWeight B a (arrange g.symm w) :=
  weylEquiv_apply B a g (fun i ↦ (w i : ℂ))

theorem rootLattice_le : (roots B a).rootLattice ≤ (integralWeight B a).range := by
  apply (AddSubgroup.closure_le _).mpr
  intro α h
  obtain ⟨i, j, _, he⟩ := positive_indices B a ⟨α, h⟩
  exact ⟨_, (integralWeight_root B a i j).trans he⟩

theorem integralWeight_mem (w : Fin n → ℤ) :
    integralWeight B a w ∈ (roots B a).weightGroup := by
  intro α h
  obtain ⟨i, j, _, he⟩ := positive_indices B a ⟨α, h⟩
  change root B i j = α at he
  refine ⟨w (a i) - w (a j), ?_⟩
  rw [← he, roots_coroot, integralWeight_coroot]

def lattice : (roots B a).Lattice where
  Q := (integralWeight B a).range
  roots := rootLattice_le B a
  integral := by
    rintro _ ⟨w, rfl⟩
    exact integralWeight_mem B a w
  stable g := by
    obtain ⟨g, rfl⟩ := (weylEquiv B a).surjective g
    rintro _ ⟨w, rfl⟩
    exact ⟨_, (weyl_integralWeight B a g w).symm⟩

def latticeEquiv : (Fin n → ℤ) ≃+ (lattice B a).Q :=
  AddMonoidHom.ofInjective (integralWeight_injective B a)

theorem latticeEquiv_val (w : Fin n → ℤ) :
    (latticeEquiv B a w).val = integralWeight B a w := rfl

theorem lattice_linear (g : S n) (w : Fin n → ℤ) :
    (lattice B a).linear (weylEquiv B a g) (latticeEquiv B a w) =
      latticeEquiv B a (arrange g.symm w) := Subtype.ext (weyl_integralWeight B a g w)

end BMSZ.Counting.Symmetric.Marked.Cartan
