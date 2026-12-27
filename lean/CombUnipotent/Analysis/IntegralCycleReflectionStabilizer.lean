import CombUnipotent.Analysis.IntegralCycleReflectionRank
import CombUnipotent.Analysis.IntegralCycleSequence
import CombUnipotent.Analysis.IntegralPolarPolynomial

/-!
# The orbitwise Grothendieck group via stabilizer representations

Fix representatives and coordinates on the acting group. A generator is a
finite-dimensional representation of one stabilizer with regular matrix
coefficients. Relations are all the equivariant short exact sequences on
that orbit. Coordinates on each fibre keep the set of generators small.
-/

noncomputable section
namespace BMSZ.Cayley.KS.Fibres

variable {α : Type*} (B : Fibres α)

/-- The order (4.9). -/
scoped instance order : PartialOrder B.K where
  le := B.Below
  le_refl x := by change x - x ∈ B.effective; rw [sub_self]; exact B.effective.zero_mem
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ := Below.antisymm

scoped instance ordered : IsOrderedAddMonoid B.K where
  add_le_add_left a b h c := by
    change b + c - (a + c) ∈ B.effective
    rwa [add_sub_add_right_eq_sub]

theorem nonneg {x : B.K} : 0 ≤ x ↔ x ∈ B.effective := by
  change x - 0 ∈ B.effective ↔ _
  rw [sub_zero]

end BMSZ.Cayley.KS.Fibres

namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Cayley.KS OrbitFibre.Regular
open scoped Classical Fibres

universe u
variable {α G ι : Type} [Group G] (U : α → Subgroup G) (r : G → ι → ℂ)
  {i : α} {X Y Z : Type u} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

def Polynomial (a : U i →* Module.End ℂ X) : Prop :=
  ∀ x, ∃ f, Expression f ∧ ∀ g : U i, f (r g.val) = a g x

structure Entry where
  base : α
  n : ℕ
  action : U base →* Module.End ℂ (Fin n → ℂ)
  regular : Polynomial U r action

variable {U r}

abbrev Entry.space (A : Entry U r) := Fin A.n → ℂ

def Entry.atBase (A : Entry U r) (h : A.base = i) (g : U i) : A.space →+ A.space :=
  (A.action ⟨g.val,by rw [h]; exact g.prop⟩).toAddMonoidHom

def Exact (A B C : Entry U r) : Prop :=
  ∃ (h : A.base = B.base) (k : C.base = B.base),
    Nonempty (Seq (S := ℂ) (A.atBase h) (B.atBase rfl) (C.atBase k))

/-- All regular representations, with the entire stabilizer acting. -/
def bundles (U : α → Subgroup G) (r : G → ι → ℂ) : Fibres α where
  ι := Entry U r
  base := Entry.base
  fibre := Entry.space
  sequence := Exact
  same := by rintro _ _ _ ⟨h,k,_⟩; exact ⟨h,k.symm⟩
  exact := by
    rintro _ _ _ ⟨_,_,⟨e⟩⟩
    exact ⟨e.j,e.q,e.inj,LinearMap.exact_iff.mpr e.exact.symm,e.onto⟩

theorem bundle_zero (A : Entry U r) [Subsingleton A.space] :
    (bundles U r).bundle A = 0 := by
  have h : Exact A A A := by
    refine ⟨rfl,rfl,⟨LinearMap.id,LinearMap.id,Function.injective_id,
      Function.surjective_id,?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩
    ext x
    exact iff_of_true ⟨x,rfl⟩ (mem_ker.mpr (Subsingleton.elim _ _))
  have he := (bundles U r).bundle_add (i := A) (j := A) (k := A) h
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem bundle_nonneg (A : Entry U r) : 0 ≤ (bundles U r).bundle A := by
  rcases Nat.eq_zero_or_pos (finrank ℂ A.space) with h|h
  · have := Module.finrank_zero_iff.mp h
    rw [bundle_zero A]
  exact ((bundles U r).nonneg).mpr ((bundles U r).bundle_effective A h)

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
  {a : U i →* Module.End ℂ X} {b : U i →* Module.End ℂ Y}
  {c : U i →* Module.End ℂ Z}

def coords (X : Type*) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] :=
  (Module.finBasis ℂ X).equivFun

def entry (h : Polynomial U r a) : Entry U r where
  base := i
  n := finrank ℂ X
  action := (coords X).conjRingEquiv.toMonoidHom.comp a
  regular := by
    intro y
    obtain ⟨f,hf,he⟩ := h ((coords X).symm y)
    exact ⟨_,hf.post (coords X).toLinearMap,fun g ↦ congrArg (coords X) (he g)⟩

def ofAction (h : Polynomial U r a) : (bundles U r).K := (bundles U r).bundle (entry h)

theorem weak_ofAction (h : Polynomial U r a) :
    (bundles U r).weak (ofAction h) = Finsupp.single i (finrank ℂ X : ℤ) := by
  refine ((bundles U r).weak_bundle (entry h)).trans ?_
  exact congrArg (fun n : ℕ ↦ Finsupp.single i (n : ℤ)) (coords X).finrank_eq.symm

theorem ofAction_nonneg (h : Polynomial U r a) : 0 ≤ ofAction h := bundle_nonneg (entry h)

theorem ofAction_zero (h : Polynomial U r a) [Subsingleton X] : ofAction h = 0 := by
  have hh : (bundles U r).Below 0 (ofAction h) := ofAction_nonneg h
  exact (hh.eq_of_weak (by rw [map_zero,weak_ofAction,Module.finrank_zero_iff.mpr
    (inferInstance : Subsingleton X),Nat.cast_zero,Finsupp.single_zero])).symm

def operators (a : U i →* Module.End ℂ X) (g : U i) : X →+ X := (a g).toAddMonoidHom

/-- Transport an equivariant exact sequence to the chosen matrix coordinates. -/
theorem ofAction_add (ha : Polynomial U r a) (hb : Polynomial U r b)
    (hc : Polynomial U r c)
    (e : Seq (S := ℂ) (operators a) (operators b) (operators c)) :
    ofAction hb = ofAction ha + ofAction hc := by
  apply (bundles U r).bundle_add
  change Exact (entry ha) (entry hb) (entry hc)
  let u := coords X
  let v := coords Y
  let w := coords Z
  refine ⟨rfl,rfl,⟨v.toLinearMap ∘ₗ e.j ∘ₗ u.symm.toLinearMap,
    w.toLinearMap ∘ₗ e.q ∘ₗ v.symm.toLinearMap,
    v.injective.comp (e.inj.comp u.symm.injective),
    w.surjective.comp (e.onto.comp v.symm.surjective),?_,?_,?_⟩⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      apply mem_ker.mpr
      change w (e.q (v.symm (v (e.j (u.symm x))))) = 0
      rw [v.symm_apply_apply,e.qj,map_zero]
    intro hy
    have h : v.symm y ∈ e.j.range := by
      rw [e.exact,mem_ker]
      exact w.map_eq_zero_iff.mp (mem_ker.mp hy)
    obtain ⟨x,hx⟩ := h
    refine ⟨u x,?_⟩
    change v (e.j (u.symm (u x))) = y
    rw [u.symm_apply_apply,hx]
    exact v.apply_symm_apply y
  · intro g x
    change v (e.j (u.symm (u (operators a g (u.symm x))))) =
      v (operators b g (v.symm (v (e.j (u.symm x)))))
    rw [u.symm_apply_apply,v.symm_apply_apply]
    exact congrArg v (e.left g (u.symm x))
  intro g y
  change w (e.q (v.symm (v (operators b g (v.symm y))))) =
    w (operators c g (w.symm (w (e.q (v.symm y)))))
  rw [v.symm_apply_apply,w.symm_apply_apply]
  exact congrArg w (e.right g (v.symm y))

/-- Isomorphic actions have equal classes, without a choice of common basis. -/
theorem ofAction_equiv (ha : Polynomial U r a) (hb : Polynomial U r b)
    (f : X ≃ₗ[ℂ] Y) (hf : ∀ g x, f (a g x) = b g (f x)) : ofAction ha = ofAction hb := by
  let Z := ULift.{u} (Fin 0 → ℂ)
  let c : U i →* Module.End ℂ Z := 1
  have hc : Polynomial U r c := fun x ↦ ⟨_,Expression.constant x,fun _ ↦ rfl⟩
  have e : Seq (S := ℂ) (operators a) (operators b) (operators c) :=
    ⟨f.toLinearMap,0,f.injective,fun z ↦ ⟨0,Subsingleton.elim _ _⟩,
      by rw [LinearEquiv.range,LinearMap.ker_zero],hf,fun _ _ ↦ Subsingleton.elim _ _⟩
  have he := ofAction_add ha hb hc e
  rwa [ofAction_zero hc,add_zero,eq_comm] at he

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
