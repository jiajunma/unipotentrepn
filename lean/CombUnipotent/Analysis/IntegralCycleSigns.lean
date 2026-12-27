import CombUnipotent.Analysis.IntegralCycleDiagram

/-! # The integral sign reading and its total dimension -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
open BMSZ.Orbit.MYD _root_.ILS
variable {x : Module.End ℂ V} {η : G →* ℂ} {E F : ILS}
  (T : RowTests s x)

variable {Y Z : Type u} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

def signs (E : ILS) (w : T.rows → Y → Y) : MarkedCycle :=
  ∑ ε, finrank ℂ (space w Finset.univ ε) • generator (diagram T E ε)

def weight (η : G →* ℂ) (E : ILS) : ClassOf.{u} T.rows MarkedCycle where
  value w := signs T E (fun i z ↦ scalar T η i • w i z)
  zero := by
    intro Y _ _ _ w
    apply Finset.sum_eq_zero
    intro ε _
    rw [Module.finrank_zero_of_subsingleton,zero_smul]
  equiv := by
    intro Y Z _ _ _ _ w t f h
    apply Finset.sum_congr rfl
    intro ε _
    exact congrArg (fun n : ℕ ↦ n • generator (diagram T E ε))
      (space_transport (w := fun i z ↦ scalar T η i • w i z)
        (t := fun i z ↦ scalar T η i • t i z) f
        (fun i z ↦ by rw [map_smul,h]) _ ε)

omit [FiniteDimensional ℂ V] in
theorem signs_pos (E : ILS) (w : T.rows → Y → Y) : 0 ≤ signs T E w := by
  apply Finset.sum_nonneg
  intro ε _
  apply nsmul_nonneg
  intro y
  simp only [generator,zero_apply,Finsupp.single_apply]
  split <;> norm_num

abbrev booleanFamilies (I : Type*) [Fintype I] : Fintype (I → Bool) := inferInstance

omit [FiniteDimensional ℂ V] in
theorem System.dimension' {I : Type*} [Fintype I] [FiniteDimensional ℂ Y]
    {w : I → Y → Y} (h : System w) (inst : Fintype (I → Bool)) :
    ∑ ε ∈ @Finset.univ _ inst, finrank ℂ (space w Finset.univ ε) = finrank ℂ Y := by
  rw [Subsingleton.elim inst (booleanFamilies I)]
  exact h.dimension

omit [FiniteDimensional ℂ V] in
theorem signs_forget (E : ILS) [FiniteDimensional ℂ Y] {w : T.rows → Y → Y}
    (h : System w) :
    forget (signs T E w) = Finsupp.single (SYD.point E.unmark) (finrank ℂ Y : ℤ) := by
  rw [signs,map_sum]
  simp_rw [map_nsmul,forget_generator,diagram_unmark]
  rw [← Finset.sum_smul]
  rw [h.dimension']
  simp [SYD.basis,Finsupp.smul_single]

omit [FiniteDimensional ℂ V] in
theorem signs_add (E : ILS) [FiniteDimensional ℂ Y]
    {X : Type u} [AddCommGroup X] [Module ℂ X]
    {a : T.rows → X →+ X} {b : T.rows → Y →+ Y} {c : T.rows → Z →+ Z}
    (e : Seq (S := ℂ) a b c) (ha : System (fun i ↦ a i))
    (hb : System (fun i ↦ b i)) (hc : System (fun i ↦ c i)) :
    signs T E (fun i ↦ b i) = signs T E (fun i ↦ a i) + signs T E (fun i ↦ c i) := by
  rw [signs,signs,signs,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ε _ ↦ by rw [e.multiplicity ha hb hc,add_smul]

end BMSZ.Analysis.SectionTen.Moment.Cycle
