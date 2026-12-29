import CombUnipotent.Howe.RestrictedDual
import CombUnipotent.Howe.AlgebraicRetraction
import CombUnipotent.Howe.TensorRelation

/-!
# Separation by compact-finite duals

Project onto a finite-dimensional stable space containing the given
vector. Average over the real compact inverse image, then extend the
equivariance to the complete complex compact cover by sheet density.
No admissibility or length assumption is needed here.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable (M : HC s X) (N : HC s Y)

theorem pull_restricted (f : X →ₗ[ℂ] Y) (h : ∀ g x, f (M.K g x) = N.K g (f x))
    {l : Dual ℂ Y} (hl : l ∈ N.restricted) : l.comp f ∈ M.restricted := by
  let T := HarishChandra.orbit (transposeAction N.K) l
  have : FiniteDimensional ℂ T := hl
  refine M.in_restricted (S := T.map f.dualMap) fun g ↦ ?_
  refine ⟨_,mem_orbit _ g _,LinearMap.ext fun x ↦ ?_⟩
  exact congrArg l (h g⁻¹ x).symm

variable [FiniteDimensional ℂ V] (hs : ClassicalCover s)

include hs in
theorem restricted_separates {x : X} (hx : x ≠ 0) :
    ∃ l : M.restricted, l.val x ≠ 0 := by
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  obtain ⟨A,ha,_,h⟩ := M.orbit x
  have ht : Orbits.LocallyFinite M.onCompact :=
    Orbits.local_of_orbit (M.reg.weak hc) M.finite_orbits
  obtain ⟨p,hp,hm,he⟩ := Orbits.projection ht A (fun k ↦ ha k.val)
  have hw := M.reg.intertwines M.reg hs.sheets p hp
  obtain ⟨D,hD⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ x).mp hx)
  refine ⟨⟨D.comp p,?_⟩,?_⟩
  · let q := p.codRestrict A hm
    refine M.in_restricted (S := LinearMap.range q.dualMap) fun g ↦ ?_
    refine ⟨(D.comp (M.K g⁻¹)).comp A.subtype,LinearMap.ext fun y ↦ ?_⟩
    exact congrArg D (hw g⁻¹ y).symm
  change D (p x) ≠ 0
  rwa [he x h]

def evaluation : X →ₗ[ℂ] Dual ℂ M.restricted := M.restricted.subtype.flip

include hs in
theorem evaluation_injective : Function.Injective M.evaluation := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  by_contra h
  obtain ⟨l,hl⟩ := M.restricted_separates hs h
  exact hl (DFunLike.congr_fun (LinearMap.mem_ker.mp hx) l)

theorem bidual_mem (x : X) : M.evaluation x ∈ (M.restrictedDual hs).restricted := by
  obtain ⟨S,hS,_,hx⟩ := M.orbit x
  refine (M.restrictedDual hs).in_restricted (S := S.map M.evaluation) fun g ↦ ?_
  refine ⟨_,hS g x hx,LinearMap.ext fun l ↦ ?_⟩
  change l.val (M.K g x) = l.val (M.K (g⁻¹)⁻¹ x)
  rw [inv_inv]

def toBidual : X →ₗ[ℂ] (M.restrictedDual hs).restricted :=
  M.evaluation.codRestrict _ (M.bidual_mem hs)

theorem toBidual_laws :
    M.Respects ((M.restrictedDual hs).restrictedDual hs) (M.toBidual hs) := by
  constructor
  · intro g x
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    change l.val (M.K g x) = l.val (M.K (g⁻¹)⁻¹ x)
    rw [inv_inv]
  intro a x
  apply Subtype.ext
  apply LinearMap.ext
  intro l
  change l.val (M.D a x) = - -l.val (M.D a x)
  rw [neg_neg]

end BMSZ.AC.HC
