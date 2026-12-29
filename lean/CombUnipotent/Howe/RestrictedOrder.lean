import CombUnipotent.Howe.RestrictedBidual

/-!
# Strict reversal on invariant submodules of the restricted dual

Pass to the quotient by the smaller submodule. Separate a nonzero
quotient vector by a compact-finite test there. Pull it back and use the
restricted bidual. This proves strict reversal on the entire lattice.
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

variable [FiniteDimensional ℂ V] (M : HC s X) (hs : ClassicalCover s)

def polarPart (T : (M.restrictedDual hs).Parts) : M.Parts where
  val := T.val.dualAnnihilator.comap M.evaluation
  property := by
    constructor
    · intro g x hx
      have h := (T.val.mem_dualAnnihilator (M.evaluation x)).mp hx
      apply (T.val.mem_dualAnnihilator _).mpr
      intro l hl
      have e := h _ (T.prop.1 g⁻¹ _ hl)
      change l.val (M.K (g⁻¹)⁻¹ x) = 0 at e
      rw [inv_inv] at e
      exact e
    intro a x hx
    have h := (T.val.mem_dualAnnihilator (M.evaluation x)).mp hx
    apply (T.val.mem_dualAnnihilator _).mpr
    intro l hl
    have e : -l.val (M.D a x) = 0 := h _ (T.prop.2 a _ hl)
    exact neg_eq_zero.mp e

theorem polar_mem (T : (M.restrictedDual hs).Parts) (x : X) :
    x ∈ (M.polarPart hs T).val ↔ ∀ l ∈ T.val, l.val x = 0 :=
  T.val.mem_dualAnnihilator (M.evaluation x)

theorem polar_anti (hm : FiniteTypes M.K) : StrictAnti (M.polarPart hs) := by
  intro A B h
  have hh : A.val < B.val := h
  refine lt_iff_le_not_ge.mpr ⟨fun x hx ↦ (M.polar_mem hs A x).mpr
    fun l hl ↦ (M.polar_mem hs B x).mp hx l (hh.le hl),?_⟩
  intro he
  obtain ⟨l,hl,hn⟩ := Set.not_subset.mp hh.not_ge
  let N := M.restrictedDual hs
  let R := quotient A.prop
  have hz : A.val.mkQ l ≠ 0 := fun e ↦ hn ((Submodule.Quotient.mk_eq_zero _).mp e)
  obtain ⟨t,ht⟩ := R.restricted_separates hs hz
  let f : N.restricted := ⟨t.val.comp A.val.mkQ,
    N.pull_restricted R _ (projection A.prop).compact t.prop⟩
  obtain ⟨x,hx⟩ := (M.restricted_bidual hs hm).2 f
  have hy (u : M.restricted) : u.val x = t.val (A.val.mkQ u) :=
    DFunLike.congr_fun (congrArg Subtype.val hx) u
  have ha : x ∈ (M.polarPart hs A).val := by
    apply (M.polar_mem hs A x).mpr
    intro u hu
    rw [hy,show A.val.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hu,map_zero]
  exact ht ((hy l).symm.trans ((M.polar_mem hs B x).mp (he ha) l hl))

theorem restricted_length (h : M.FiniteLength) : (M.restrictedDual hs).FiniteLength := by
  have ht := M.polar_anti hs (M.finiteTypes_of_length hs h)
  exact ⟨Subrelation.wf (fun {_ _} e ↦ ht e) (InvImage.wf (M.polarPart hs) h.dcc),
    Subrelation.wf (fun {_ _} e ↦ ht e) (InvImage.wf (M.polarPart hs) h.acc)⟩

end BMSZ.AC.HC
