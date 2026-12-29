import CombUnipotent.Howe.IntegralAdjointLift

/-!
# Orthogonal splitting in the smooth category

Pull the middle form back along the injection. Its smooth adjoint
is a retraction. The complementary operator factors through the
given open quotient, so both splitting maps are continuous.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient
open BMSZ.Analysis.Positive

variable {A : ClassicalGroup} {d : A.CoverData} {X Y Z : Action A.G}
  (c : CasselmanWallach d (operators X)) (e : CasselmanWallach d (operators Y))
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f) (hi : Function.Injective f)
  {K : Form Y.V} (v : UnitaryForm (fun g ↦ operators Y g) K)

def pulledForm (K : Form Y.V) : Form X.V where
  toFun x := (K (f x)).comp f.toLinearMap
  map_add' := by
    intro x y
    ext z
    change K (f (x + y)) (f z) = K (f x) (f z) + K (f y) (f z)
    rw [map_add,map_add,LinearMap.add_apply]
  map_smul' := by
    intro r x
    ext y
    change K (f (r • x)) (f y) = starRingEnd ℂ r • K (f x) (f y)
    rw [map_smul,map_smulₛₗ,LinearMap.smul_apply]

include v hf hi in
theorem pulledForm_unitary : UnitaryForm (fun g ↦ operators X g) (pulledForm f K) where
  continuous := v.continuous.comp
    ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))
  hermitian x y := v.hermitian (f x) (f y)
  positive x hx := v.positive _ ((map_ne_zero_iff _ hi).mpr hx)
  invariant g x y := by
    change K (f (X.act g x)) (f (X.act g y)) = K (f x) (f y)
    rw [hf g x,hf g y]
    exact v.invariant g _ _

include c e hf hi v in
theorem smooth_retraction :
    ∃ r : Y.V →L[ℂ] X.V, Y.Intertwines X r ∧ Function.LeftInverse r f ∧
      ∀ y x, K (f (r y)) (f x) = K y (f x) := by
  have u := pulledForm_unitary (X := X) (Y := Y) f hf hi v
  exact ⟨_,adjoint_intertwines c e u v f hf,adjoint_left_inverse c e u v f hf (fun _ _ ↦ rfl),
    adjoint_pair c e u v f hf⟩

variable (g : Y.V →L[ℂ] Z.V) (hg : Y.Intertwines Z g)
  (hs : Function.Surjective g) (ho : IsOpenMap g) (h : Function.Exact f g)

include hf hg hs ho h in
theorem section_of_retraction (r : Y.V →L[ℂ] X.V) (hr : Y.Intertwines X r)
    (he : Function.LeftInverse r f) :
    ∃ s : Z.V →L[ℂ] Y.V, Z.Intertwines Y s ∧ Function.RightInverse s g ∧
      ∀ y, f (r y) + s (g y) = y := by
  let p : Y.V →L[ℂ] Y.V := ContinuousLinearMap.id ℂ _ - f.comp r
  have hp (y) : p y = y - f (r y) := rfl
  have hd : g.toLinearMap.ker ≤ p.toLinearMap.ker := by
    intro y hy
    obtain ⟨x,rfl⟩ := (h y).mp hy
    change p (f x) = 0
    rw [hp,he x,sub_self]
  let e := g.toLinearMap.quotKerEquivOfSurjective hs
  let b := (g.ker.liftQ p.toLinearMap hd).comp e.symm.toLinearMap
  have hb (y) : b (g y) = p y := by
    change (g.ker.liftQ p.toLinearMap hd) (e.symm (g y)) = _
    exact congrArg _ (LinearMap.quotKerEquivOfSurjective_symm_apply g.toLinearMap hs y)
  have hc : Continuous b := by
    rw [(ho.isQuotientMap g.continuous hs).continuous_iff,show b ∘ g = p from funext hb]
    exact p.continuous
  let s : Z.V →L[ℂ] Y.V := ⟨b,hc⟩
  have ht (y) : s (g y) = y - f (r y) := hb y
  refine ⟨s,?_,?_,fun y ↦ by rw [ht,add_sub_cancel]⟩
  · intro a z
    obtain ⟨y,rfl⟩ := hs z
    rw [← hg a y,ht,ht,hr a y,hf a _,map_sub]
  · intro z
    obtain ⟨y,rfl⟩ := hs z
    rw [ht,map_sub,(h _).mpr ⟨r y,rfl⟩,sub_zero]

include c e hf hi v hg hs ho h in
theorem smooth_split :
    ∃ (r : Y.V →L[ℂ] X.V) (s : Z.V →L[ℂ] Y.V),
      Y.Intertwines X r ∧ Z.Intertwines Y s ∧ Function.LeftInverse r f ∧
      Function.RightInverse s g ∧ (∀ y, f (r y) + s (g y) = y) ∧
      ∀ z x, K (s z) (f x) = 0 := by
  obtain ⟨r,hr,he,hu⟩ := smooth_retraction c e f hf hi v
  obtain ⟨s,hu',hs',hl⟩ := section_of_retraction f hf g hg hs ho h r hr he
  refine ⟨r,s,hr,hu',he,hs',hl,fun z x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := hs z
  have eq : s (g y) = y - f (r y) := eq_sub_of_add_eq' (hl y)
  rw [eq,map_sub,LinearMap.sub_apply,hu,sub_self]

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
