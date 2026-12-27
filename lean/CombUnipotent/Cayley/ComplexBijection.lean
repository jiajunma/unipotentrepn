import CombUnipotent.Cayley.ComplexOrbits

/-! # Equation (9.10) with no choices in the label and every allowed diagram realized -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} {xs : DualPart}
variable [FiniteDimensional ℂ V] {o : Bool} (he : C.ε = if o then 1 else -1)
  {O : orbits C} {w : ℕ → ℕ}

include he in
theorem label_mem (h : Skew C ρ) : label ρ ∈ diagrams o (finrank ℂ V) := by
  obtain ⟨l,hl⟩ := raising ρ
  have hc := nilpotent_columns hl
  exact diagram_iff.mpr ⟨_,hc.partition (h Sl.E) he,hc.size,label_rows h hc⟩

include he in
theorem realize_label (hw : w ∈ diagrams o (finrank ℂ V)) :
    ∃ O : orbits C, ∃ ρ, Represents O ρ ∧ label ρ = w := by
  obtain ⟨xs,hx,hd,hr⟩ := diagram_iff.mp hw
  obtain ⟨T,ht,hc⟩ := hx.matrix he hd
  obtain ⟨A,ha⟩ := realize_E ht hc
  have hk : HasColumns (A.hom Sl.E) xs := by rwa [ha]
  have hn := (columns_e.mpr hk).nilpotent
  refine ⟨⟨_,_,A.skew Sl.e,hn,rfl⟩,A.hom,⟨A.skew,A.skew.orbit,KS.mem _ _⟩,?_⟩
  funext n
  exact Nat.add_right_cancel (((label_rows A.skew hk) n).trans (hr n).symm)

def classify (he : C.ε = if o then 1 else -1) (O : orbits C) :
    diagrams o (finrank ℂ V) :=
  ⟨label (equation_9_3 O).choose,label_mem he (equation_9_3 O).choose_spec.1⟩

theorem classify_eq (h : Represents O ρ) : (classify he O).val = label ρ :=
  (same_label (equation_9_3 O).choose_spec h).mp rfl

include he in
theorem bijective : Function.Bijective (classify he) := by
  constructor
  · intro O P h
    exact (same_label (equation_9_3 O).choose_spec
      (equation_9_3 P).choose_spec).mpr (congrArg Subtype.val h)
  · intro w
    obtain ⟨O,ρ,h,r⟩ := realize_label he w.prop
    exact ⟨O,Subtype.ext ((classify_eq he h).trans r)⟩

def equation_9_10 (he : C.ε = if o then 1 else -1) :
    orbits C ≃ diagrams o (finrank ℂ V) :=
  Equiv.ofBijective (classify he) (bijective he)

theorem multiplicity_formula (h : Represents O ρ) (n : ℕ) :
    (equation_9_10 he O).val n = finrank ℂ (Mult ρ n) :=
  congrFun (classify_eq he h) n

end JM

end BMSZ.Cayley
