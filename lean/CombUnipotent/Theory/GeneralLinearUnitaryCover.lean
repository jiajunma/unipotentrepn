import CombUnipotent.Theory.GeneralLinearUnitaryModels

/-! # The genuine character of the cover of GL over ℝ in Construction (2.6) -/

noncomputable section

namespace BMSZ.Theory.GLUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open Matrix UnitaryLift
open GoodUnitary (Slots)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The Cartesian square in Construction (2.6) as an equalizer. -/
def cover (ι : Type) [DecidableEq ι] [Fintype ι] : Subgroup (GL ι ℝ × ℂˣ) :=
  (((Units.coeHom ℂ).comp (MonoidHom.snd (GL ι ℝ) ℂˣ)) ^ 2).eqLocus
    ((signDet ι).comp (MonoidHom.fst (GL ι ℝ) ℂˣ))

theorem mem_cover (x : GL ι ℝ × ℂˣ) :
    x ∈ cover ι ↔ (x.2 : ℂ) ^ 2 = signDet ι x.1 := by
  unfold cover
  change (((Units.coeHom ℂ).comp (MonoidHom.snd (GL ι ℝ) ℂˣ)) ^ 2) x = _ ↔ _
  rw [MonoidHom.pow_apply]
  rfl

def projection (ι : Type) [DecidableEq ι] [Fintype ι] : cover ι →* GL ι ℝ :=
  (MonoidHom.fst _ _).comp (cover ι).subtype

def chi (ι : Type) [DecidableEq ι] [Fintype ι] : cover ι →* ℂ :=
  (Units.coeHom ℂ).comp ((MonoidHom.snd _ _).comp (cover ι).subtype)

theorem chi_continuous : Continuous (chi ι) :=
  Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)

theorem chi_square (x : cover ι) : chi ι x ^ 2 = signDet ι (projection ι x) :=
  (mem_cover x.val).mp x.property

theorem chi_fourth (x : cover ι) : chi ι x ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,chi_square,sq_eq_one_iff]
  exact signDet_cases _

theorem chi_norm (x : cover ι) : Complex.normSq (chi ι x) = 1 := by
  apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) (by decide : 4 ≠ 0)).mp
  rw [← map_pow,chi_fourth,map_one]

theorem chi_values (x : cover ι) :
    (chi ι x = 1 ∨ chi ι x = -1) ∨ (chi ι x = Complex.I ∨ chi ι x = -Complex.I) := by
  rw [← sq_eq_one_iff,← sq_eq_sq_iff_eq_or_eq_neg,chi_square,Complex.I_sq]
  exact signDet_cases _

theorem projection_onto (ι : Type) [DecidableEq ι] [Fintype ι] :
    Function.Surjective (projection ι) := by
  intro g
  rcases signDet_cases g with h|h
  · refine ⟨⟨(g,1),(mem_cover _).mpr ?_⟩,rfl⟩
    exact (one_pow 2).trans h.symm
  · refine ⟨⟨(g,Units.mk0 Complex.I Complex.I_ne_zero),(mem_cover _).mpr ?_⟩,rfl⟩
    exact Complex.I_sq.trans h.symm

def deck (ι : Type) [DecidableEq ι] [Fintype ι] : cover ι :=
  ⟨(1,-1),(mem_cover _).mpr (by simp)⟩

theorem chi_deck : chi ι (deck ι) = -1 := rfl

theorem projection_deck : projection ι (deck ι) = 1 := rfl

theorem deck_ne : deck ι ≠ 1 := by
  intro h
  have := congrArg (chi ι) h
  rw [chi_deck,map_one] at this
  norm_num at this

theorem deck_central (x : cover ι) : deck ι * x = x * deck ι := by
  apply Subtype.ext
  apply Prod.ext
  · change 1 * x.val.1 = x.val.1 * 1
    simp
  · exact mul_comm _ _

theorem fiber (x y : cover ι) :
    projection ι x = projection ι y ↔ x = y ∨ x = deck ι * y := by
  constructor
  · intro h
    have he := (chi_square x).trans ((congrArg (signDet ι) h).trans (chi_square y).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp|hn
    · exact Or.inl (Subtype.ext (Prod.ext h (Units.ext hp)))
    · right
      refine Subtype.ext (Prod.ext ?_ (Units.ext ?_))
      · change projection ι x = projection ι (deck ι * y)
        rw [map_mul,projection_deck,one_mul,h]
      · change chi ι x = chi ι (deck ι * y)
        rw [map_mul,chi_deck,neg_one_mul,hn]
  · rintro (rfl|rfl)
    · rfl
    · rw [map_mul,projection_deck,one_mul]

def genuine (X : Action (GL ι ℝ)) : Action (cover ι) :=
  twist (projection ι) (chi ι) X

theorem genuine_deck (X : Action (GL ι ℝ)) (v : (genuine X).V) :
    (genuine X).act (deck ι) v = -v := by
  change chi ι (deck ι) • X.act (projection ι (deck ι)) v = -v
  rw [projection_deck,map_one,chi_deck,neg_one_smul]
  rfl

theorem genuine_iff (X : Action (GL ι ℝ)) :
    Unitarizable (genuine X) ↔ Unitarizable X :=
  twist_iff (projection_onto _) chi_norm

/-- This notation also accepts the real family when its label is a variable. -/
def covered {q : Bool} {xs : DualPart} (hr : q = false) (X : Action (Group q xs)) :
    Action (cover (Slots xs)) := by
  subst q
  exact genuine X

theorem covered_unitary {q : Bool} {xs : DualPart} (hr : q = false)
    {X : Action (Group q xs)} (hu : Unitarizable X) : Unitarizable (covered hr X) := by
  subst q
  exact (genuine_iff X).mpr hu

theorem covered_deck {q : Bool} {xs : DualPart} (hr : q = false)
    (X : Action (Group q xs)) (v : (covered hr X).V) :
    (covered hr X).act (deck (Slots xs)) v = -v := by
  subst q
  exact genuine_deck X v

end BMSZ.Theory.GLUnitary
