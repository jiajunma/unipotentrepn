import CombUnipotent.Theory.SectionCompactModel

/-! # Normalized Levi action on the compact overlap -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

/-- The section of the quotient map to the parabolic need not
multiply. The operators on the given coefficient module do. -/
structure LeviLaw (S : Sections D X Y) : Prop where
  one : ∀ x, X.act (S.levi 1) x = x
  mul : ∀ p q x, X.act (S.levi (p*q)) x = X.act (S.levi p) (X.act (S.levi q) x)

/-- The full overlap is used, including the kernel of a cover. -/
def TrivialOverlap (D : Decomposition Q dk) : Prop :=
  ∀ (p : Q) (k : K), (p : G) = k → D.δ p = 1

/-- The compact transformation law in the right translation convention. -/
def CompactLaw (S : Sections D X Y) (f : K → X.V) : Prop :=
  ∀ (p : Q) (k : K), (p : G) = k → ∀ l : K, f (k*l) = X.act (S.levi p) (f l)

def normalizedOperator (S : Sections D X Y) (p : Q) : X.V →ₗ[ℂ] X.V :=
  (Real.sqrt (D.δ p) : ℂ) • X.act (S.levi p)

theorem compact_covariant (h : TrivialOverlap D) (y : Y.V) :
    CompactLaw S (fun k ↦ S.realize y k) := by
  intro p k e l
  change S.realize y ((k : G)*l) = _
  rw [← e,S.covariance,h p k e,Real.sqrt_one,Complex.ofReal_one,one_smul]

theorem normalizedOperator_one (m : LeviLaw S) (x : X.V) :
    normalizedOperator S 1 x = x := by
  change (Real.sqrt (D.δ 1) : ℂ) • X.act (S.levi 1) x = x
  rw [map_one,Real.sqrt_one,Complex.ofReal_one,one_smul,m.one]

/-- Compact-finite regularity will only be needed on K. -/
def extendCompact (S : Sections D X Y) (f : K → X.V) (g : G) : X.V :=
  normalizedOperator S (D.q g) (f (D.κ g))

end BMSZ.Theory.LeviExtension
