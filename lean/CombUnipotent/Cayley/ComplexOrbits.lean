import CombUnipotent.Cayley.Rows

/-! # The complex nilpotent orbit set and the simultaneous condition (9.3) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} {xs : DualPart}

theorem Rows.unique {ys : DualPart} {w : ℕ → ℕ} (h : Rows xs w) (k : Rows ys w) (i : ℕ) :
    xs.getD i 0 = ys.getD i 0 := by
  let l := xs.length + ys.length + i
  suffices ∀ j ≤ l, xs.getD j 0 = ys.getD j 0 from this i (by unfold l; omega)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show xs.length ≤ l by unfold l; omega),
      List.getElem?_eq_none (show ys.length ≤ l by unfold l; omega)]
  | of_succ j _ ih => rw [← h j,← k j,ih]

/-- The full group, including both components in the orthogonal case. -/
def orbits (C : ClassicalSpace V) : Set (Set (Module.End ℂ V)) :=
  {O | ∃ T ∈ C.g, IsNilpotent T ∧ Moment.Mode.full.orbit C T = O}

def Represents (O : orbits C) (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :=
  Skew C ρ ∧ ρ Sl.X ∈ O.val ∧ ρ Sl.e ∈ O.val

variable [FiniteDimensional ℂ V] {O P : orbits C}

theorem equation_9_3 (O : orbits C) : ∃ ρ, Represents O ρ := by
  obtain ⟨T,ht,hn,he⟩ := O.prop
  obtain ⟨A,ha⟩ := realize_e ht hn
  have hh : KS.orbit C.isometryGroup (A.hom Sl.e) = O.val := ha.symm ▸ he
  exact ⟨A.hom,A.skew,hh ▸ A.skew.orbit,hh ▸ KS.mem _ _⟩

omit [FiniteDimensional ℂ V] in
theorem Represents.orbit (h : Represents O ρ) :
    KS.orbit C.isometryGroup (ρ Sl.e) = O.val := by
  obtain ⟨T,_,_,he⟩ := O.prop
  have hh : ρ Sl.e ∈ KS.orbit C.isometryGroup T := by
    have hx := h.2.2
    rw [← he] at hx
    exact hx
  exact (KS.equal.mpr hh).symm.trans he

theorem equivalent_orbit (h : Represents O ρ) (k : Represents P π) :
    O = P ↔ Equivalent C ρ π := by
  rw [Subtype.ext_iff,← h.orbit,← k.orbit,KS.equal]
  refine ⟨unique_e h.1 k.1,?_⟩
  rintro ⟨g,hg,ha⟩
  exact ⟨g,hg,KS.conj_eq.mpr (ha Sl.e)⟩

theorem unique (h : Represents O ρ) (k : Represents O π) : Equivalent C ρ π :=
  (equivalent_orbit h k).mp rfl

def label (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ) := finrank ℂ (Mult ρ n)

theorem label_rows (h : Skew C ρ) (hc : HasColumns (ρ Sl.E) xs) : Rows xs (label ρ) :=
  row_length h (columns_X.mpr hc)

theorem same_label (h : Represents O ρ) (k : Represents P π) :
    O = P ↔ label ρ = label π := by
  obtain ⟨l,hl⟩ := raising ρ
  obtain ⟨m,hm⟩ := raising π
  have ha := nilpotent_columns hl
  have hb := nilpotent_columns hm
  rw [equivalent_orbit h k]
  constructor
  · rintro ⟨g,_,hg⟩
    exact funext fun i ↦ (hg.push i).finrank_eq
  · intro e
    apply (equivalent_iff h.1 k.1 ha).mpr
    have hr := label_rows h.1 ha
    rw [e] at hr
    exact HalfFlag.of_height (raising π) fun i ↦
      (hr.unique (label_rows k.1 hb) i).trans (hb.height i)

end JM

end BMSZ.Cayley
