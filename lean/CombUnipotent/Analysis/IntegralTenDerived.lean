import CombUnipotent.Analysis.IntegralTenLayer

/-! # Enveloping algebra operators and their actions on closed subquotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}

def Derived (t : G →* (X →L[ℂ] X)) (d : R →ₐ[ℂ] Module.End ℂ X) : Prop :=
  Algebra.adjoin ℂ {r | ∃ a : ℝ → G, ∀ (x : X) (L : X →L[ℂ] ℂ),
    HasDerivAt (fun u ↦ L (t (a u) x)) (L (d r x)) 0} = ⊤

def Stable (t : G →* (X →L[ℂ] X)) (d : R →ₐ[ℂ] Module.End ℂ X) : Prop :=
  ∀ (M : Invariant t) (r : R) (x : X), x ∈ M.val → d r x ∈ M.val

theorem Derived.stable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    (h : Derived t d) : Stable t d := by
  intro M r
  unfold Derived at h
  have hr := SetLike.ext_iff.mp h r |>.mpr (by trivial)
  refine Algebra.adjoin_induction
    (motive := fun r _ ↦ ∀ x, x ∈ M.val → d r x ∈ M.val) ?_ ?_ ?_ ?_ hr
  · rintro r ⟨a,ha⟩ x hx
    have := separating_quotient M.prop.1
    apply (Submodule.Quotient.mk_eq_zero M.val).mp
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have he (u : ℝ) : (L.comp M.val.mkQL) (t (a u) x) = 0 := by
      have hv : M.val.mkQL (t (a u) x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (M.prop.2 _ _ hx)
      exact (congrArg L hv).trans (map_zero L)
    have hd := ha x (L.comp M.val.mkQL)
    simp only [he] at hd
    rw [map_zero]
    exact hd.unique (hasDerivAt_const _ _)
  · intro c x hx
    rw [AlgHom.commutes]
    exact M.val.smul_mem c hx
  · intro a b _ _ ha hb x hx
    rw [map_add]
    exact M.val.add_mem (ha x hx) (hb x hx)
  · intro a b _ _ ha hb x hx
    rw [map_mul]
    exact ha _ (hb x hx)

variable (h : Stable t d) (M S : Invariant t)

def onSub (r : R) : Module.End ℂ M.val :=
  (d r).restrict (h M r)

/-- The induced action of a single element before imposing the algebra laws. -/
def descend (r : R) : Module.End ℂ (Layer M S) :=
  (over M S).mapQ (over M S) (onSub h M r) (fun x hx ↦
    show d r x.val ∈ S.val from h S r _ hx)

def action : R →ₐ[ℂ] Module.End ℂ (Layer M S) where
  toFun := descend h M S
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    have he : onSub h M 0 y = 0 := Subtype.ext (by change d 0 y.val = 0; rw [map_zero]; rfl)
    exact (congrArg (over M S).mkQ he).trans (map_zero _)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    have he : onSub h M (a+b) y = onSub h M a y + onSub h M b y := by
      apply Subtype.ext
      change d (a+b) y.val = _
      rw [map_add]
      rfl
    exact (congrArg (over M S).mkQ he).trans (map_add _ _ _)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    have he : onSub h M 1 y = y := Subtype.ext (by change d 1 y.val = _; rw [map_one]; rfl)
    exact congrArg (over M S).mkQ he
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    have he : onSub h M (a*b) y = onSub h M a (onSub h M b y) := by
      apply Subtype.ext
      change d (a*b) y.val = _
      rw [map_mul]
      rfl
    exact congrArg (over M S).mkQ he
  commutes' c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    have he : onSub h M (algebraMap ℂ R c) y = c • y := by
      apply Subtype.ext
      change d (algebraMap ℂ R c) y.val = _
      rw [AlgHom.commutes]
      rfl
    exact (congrArg (over M S).mkQ he).trans (map_smul _ _ _)

theorem action_mk (r : R) (x : M.val) :
    action h M S r ((over M S).mkQ x) = (over M S).mkQ (onSub h M r x) := rfl

end InductionStep

end BMSZ.Analysis.SectionTen
