import CombUnipotent.Analysis.IntegralCycleReflectionComparison

/-!
# Using the full stabilizers in the geometric lift (Propositions 8.12 and 8.16)

The orbit table interface accepts arbitrary families of functions. Extend
the bundle class by zero off the finite-dimensional regular actions and
prove that the extension is invariant under all changes of coordinates.
For the geometric applications every reading is on a regular action.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS
open scoped Classical Fibres

universe u
variable {α G ι : Type} [Group G] (U : α → Subgroup G) (r : G → ι → ℂ)
  (i : α) {X Y : Type u} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def Realized (t : U i → X → X) : Prop :=
  ∃ a : U i →* Module.End ℂ X, FiniteDimensional ℂ X ∧ Polynomial U r a ∧
    ∀ g x, t g x = a g x

def read (t : U i → X → X) : (bundles U r).K :=
  if h : Realized U r i t then
    let _ := h.choose_spec.1
    ofAction h.choose_spec.2.1
  else 0

variable {U r i} {t : U i → X → X} {w : U i → Y → Y}

theorem Realized.transport (ht : Realized U r i t) (f : X ≃ₗ[ℂ] Y)
    (hf : ∀ g x, f (t g x) = w g (f x)) : Realized U r i w := by
  obtain ⟨a,h,ha,he⟩ := ht
  refine ⟨f.conjRingEquiv.toMonoidHom.comp a,Module.Finite.of_surjective f.toLinearMap
    f.surjective,?_,?_⟩
  · intro y
    obtain ⟨F,hF,hx⟩ := ha (f.symm y)
    exact ⟨_,hF.post f.toLinearMap,fun g ↦ congrArg f (hx g)⟩
  intro g y
  change w g y = f (a g (f.symm y))
  rw [← he,hf,f.apply_symm_apply]

theorem read_equiv (r : G → ι → ℂ) (f : X ≃ₗ[ℂ] Y)
    (hf : ∀ g x, f (t g x) = w g (f x)) : read U r i t = read U r i w := by
  by_cases ht : Realized U r i t
  · have hw := ht.transport f hf
    have := ht.choose_spec.1
    have := hw.choose_spec.1
    rw [read,read,dite_eq_left ht,dite_eq_left hw]
    apply ofAction_equiv _ _ f
    intro g x
    rw [← ht.choose_spec.2.2,← hw.choose_spec.2.2,hf]
  have hw : ¬Realized U r i w := by
    intro h
    apply ht
    apply h.transport f.symm
    intro g y
    apply f.injective
    rw [f.apply_symm_apply,hf,f.apply_symm_apply]
  rw [read,read,dite_eq_right ht,dite_eq_right hw]

theorem read_action [FiniteDimensional ℂ X] {a : U i →* Module.End ℂ X}
    (ha : Polynomial U r a) : read U r i (fun g x ↦ a g x) = ofAction ha := by
  have ht : Realized U r i (fun g x ↦ a g x) := ⟨a,inferInstance,ha,fun _ _ ↦ rfl⟩
  rw [read,dite_eq_left ht]
  exact ofAction_equiv _ _ (LinearEquiv.refl ℂ X) fun g x ↦ (ht.choose_spec.2.2 g x).symm

def classOf (U : α → Subgroup G) (r : G → ι → ℂ) (i : α) :
    ClassOf.{u} (U i) (bundles U r).K where
  value := read U r i
  zero := by
    intro X _ _ _ t
    unfold read
    split
    · exact ofAction_zero _
    rfl
  equiv f hf := read_equiv r f hf

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} (J : Indexed (dualCover s) O)
  {K : Type*} {ρ : K → G}

def table : OrbitTable.{u,0} s xs (full (dualCover s) O).K where
  n := Fintype.card O.points
  x j := O.matrix (Indexed.enum O j)
  in_slice j := J.slice _
  columns j := O.column _ (Indexed.enum O j).prop
  K j := groupAt (dualCover s) O (Indexed.enum O j)
  incl _ := Subtype.val
  fixes j g := by
    have he := fixed (Indexed.enum O j) g⁻¹
    rw [Subgroup.coe_inv,inv_inv] at he
    exact he
  weight j := classOf _ _ _

omit [FiniteDimensional ℂ V] in
theorem atPoint {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M] {v : G → M →+ M}
    {d : Compatible (dualCover s) v} (ha : d.Algebraic) (j) :
    (table J).atPoint d j = term d (Indexed.enum O j) := by
  have := finite_fibre M (O.matrix (Indexed.enum O j))
  rw [term_eq ha]
  exact read_action (regular ha (Indexed.enum O j))

/-- The full stabilizer table satisfies the same geometric hypotheses as
the table that records joint sign multiplicities. -/
theorem formula (hc : Covers (dualCover s) ρ) :
    (table.{u} J).Formula ((associated J hc).via ρ) := by
  apply Reduced.formula
  intro M _ _ _ _ _ v d ha _
  exact Fintype.sum_equiv (Indexed.enum O).symm (term d) ((table J).atPoint d)
    (fun i ↦ (congrArg (term d) ((Indexed.enum O).apply_symm_apply i).symm).trans
      (atPoint J ha _).symm)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
