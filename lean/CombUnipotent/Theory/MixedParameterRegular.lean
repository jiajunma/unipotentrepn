import CombUnipotent.Theory.MixedParameterScope

/-! # The same smooth representatives on the enlarged atlas -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)
  (r : M.Registered D) (f : Key → Bool) (k : Key)
variable (a : SmoothCategory (M.representatives r.stable) (b.charts r))

include a in
theorem category : SmoothCategory (M.representatives r.stable) (charts b r f) where
  presentation := by
    intro S s z u
    apply every b r f _ _ u
    · intro R i w v Y hY
      obtain ⟨X,hX,t,ht⟩ := a.presentation v Y hY
      exact ⟨X,hX,t,ht.trans (include_group b r f v).symm⟩
    · intro i c Y hY
      obtain ⟨X,hX,t,ht⟩ := a.presentation (b.shownAt r i.witness c) Y hY
      let Z : Smooth (marked b f i c) :=
        { E := X.E, π := X.π, strong := X.strong, d := X.d, compat := X.compat }
      exact ⟨Z,hX,⟨t.group,t.e,t.comm⟩,ht.trans (located_group b r f i c).symm⟩
  lines := by
    intro S s z u
    apply every b r f _ _ u
    · intro R i w v χ
      rw [include_group]
      exact a.lines v χ
    · intro i c χ
      rw [located_group]
      exact a.lines (b.shownAt r i.witness c) χ

variable {E : LocalData} [LocalAssumptions E] (g : ConstructionModel E (b.charts r))
  (h : (position b r f k).PrimitiveCut)

/-- The tests and the differentiated action in the parabolic family
come from the common real form and its original smooth category. -/
def block : Position.SmoothBlock (extendScope E) (position b r f k) where
  tests := frame b k (f k)
  cut := h
  reg i hi := ((category b r f a).differentiated (position b r f k) i hi).some
  tower := by
    obtain ⟨N,k',v,e⟩ := g.tower
    exact ⟨N,k',⟨v.categories,v.pairs⟩,e⟩

end BMSZ.Theory.MixedParameter
