import CombUnipotent.Theory.MixedParameterTransport

/-! # No change to the good packets or the oscillator comparison -/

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
variable {xs : DualPart} {s : Kind} {z : Signs} {i : M.A}

theorem original {S : Stage} (h : S ∈ (charts b r f).models)
    (o : OrbitInput S.rows (root S.sig.kind)) : S ∈ (b.charts r).models := by
  rcases h with e|⟨l,e⟩
  · exact e
  change stage b l (f l) = S at e
  subst S
  rw [kind] at o
  exact (l.mixed o).elim

theorem belongs (o : OrbitInput xs (root s)) :
    (charts b r f).Belongs xs s z i ↔ (b.charts r).Belongs xs s z i := by
  constructor
  · rintro ⟨S,X,rfl,rfl,rfl,⟨h,hi,t,e⟩,ha⟩
    have g := original b r f h o
    exact ⟨S,X,rfl,rfl,rfl,⟨g,hi,t,e.trans (old_coords b r f g)⟩,ha⟩
  · rintro ⟨S,X,rfl,rfl,rfl,h,ha⟩
    exact ⟨S,X,rfl,rfl,rfl,include_presentation b r f h,ha⟩

def classes (o : OrbitInput xs (root s)) (z : Signs) :
    (charts b r f).Unip xs s z ≃ (b.charts r).Unip xs s z :=
  Equiv.subtypeEquivRight fun _ ↦ belongs b r f o

variable {L : LiftPlan}

theorem forms (a : TowerForms L (b.charts r)) : TowerForms L (charts b r f) :=
  ⟨fun p ↦ Or.inl (a.models p),a.pairs⟩

def tower (a : TowerPlan L (b.charts r)) : TowerPlan L (charts b r f) where
  forms := forms b r f a.forms
  chars := row_characters b r f a.chars
  origin := a.origin
  line p := include_presentation b r f (a.line p)
  tensor p i hi := by
    obtain ⟨u⟩ := a.tensor p i hi
    have hs : ((forms b r f a.forms).src p).group = (a.forms.src p).group :=
      include_group b r f (a.forms.src p)
    have ht : ((forms b r f a.forms).out p).group = (a.forms.out p).group :=
      include_group b r f (a.forms.out p)
    refine ⟨⟨u.i,?_,?_⟩⟩
    · intro g x y
      rw [hs]
      exact u.source_act g x y
    · intro g x y
      rw [ht]
      exact u.target_act g x y

end BMSZ.Theory.MixedParameter
