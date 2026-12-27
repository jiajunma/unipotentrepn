import CombUnipotent.Analysis.IntegralFockHalfAdvance

/-! # The half-determinant transport law for both factors of a Howe motion -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.DualMotion
open Module Heisenberg RootDensity SectionTen.Moment.Fock.Schrodinger

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank} {l : ℕ}
  {X : Defining s t} {Y : Defining a r} (D : DualMotion X Y l)

def onFirst (g : G) := pair D.howe (X.data.rep g) 1
def onLast (b : H) := pair D.howe 1 (Y.data.rep b)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [T1Space H]
  [Finite X.data.rep.ker] [Finite Y.data.rep.ker]

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T1Space H] [Finite Y.data.rep.ker] in
theorem advance_first {γ : ℝ → G} (U : Axis X.data.rep γ)
    {j : G} (hj : (X.data.rep j).val.toLinearMap = X.space.L) (g : G) (u : ℝ) :
    (D.first.phase g (γ u) : ℂ)^2 * Half.factor D.first D.onFirst (g * γ u) =
      Half.factor D.first D.onFirst g := by
  have hk := D.first_unitary j (compact_L _ hj)
  let T : Line D.basis := {
    move t := D.first.lift (γ t)
    one v := by rw [U.zero]; exact D.first.one_op v
    add := D.first.axis_mul hk U.zero U.add U.cont (U.conjugate hj)
    strong v := (D.first.strong v).comp U.cont
    phase t := D.onFirst (γ t)
    zero := by rw [onFirst,U.zero,map_one]; rfl
    cover t := D.src _
    Z := pushTarget Y.V U.Z.val
    lie := by
      rw [pushTarget_eq]
      exact SectionTen.Moment.Fock.lie_mem D.howe U.Z.prop.1 Y.space.g.zero_mem
    diff := by
      intro f L
      let B : Module.End ℂ X.V →ₗ[ℂ] ℂ := (L.comp (LinearMap.applyₗ f)).comp
        (LinearMap.llcomp ℂ X.V X.V Y.V).flip
      have ht := (U.tangent B).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
      simp only [Function.comp_def,Pi.neg_apply,U.inverse,map_inv,neg_smul,one_smul] at ht
      rw [pushTarget_eq,SectionTen.Moment.Fock.lie_apply,LinearMap.zero_comp,zero_sub,map_neg]
      exact ht }
  have R : Line.Reflection T := {
    law s t := by
      change D.onFirst (γ (s+t)) = D.onFirst (γ s) * D.onFirst (γ t)
      rw [onFirst,onFirst,onFirst,U.add,map_mul,← pair_mul,one_mul]
    reverse t f := by
      ext x
      change Y.space.L (f (X.space.L ((X.data.rep (γ t)).val.symm x))) =
        Y.space.L (f ((X.data.rep (γ (-t))).val.symm (X.space.L x)))
      have hi (s) : (X.data.rep (γ s)).val.symm = (X.data.rep (γ (-s))).val := by
        rw [U.inverse,map_inv]; rfl
      rw [hi t,hi (-t),neg_neg,U.reverse]
    flip := D.first.lift j
    compact := hk
    conjugate := D.first.axis_reverse hk (U.conjugate hj) }
  refine Half.advance D.first D.onFirst g _ (D.src g) R u rfl ?_
  change D.onFirst (g * γ u) = D.onFirst g * D.onFirst (γ u)
  rw [onFirst,onFirst,onFirst,map_mul,← pair_mul,one_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G] [Finite X.data.rep.ker] in
theorem advance_last {γ : ℝ → H} (U : Axis Y.data.rep γ)
    {j : H} (hj : (Y.data.rep j).val.toLinearMap = Y.space.L) (g : H) (u : ℝ) :
    (D.last.phase g (γ u) : ℂ)^2 * Half.factor D.last D.onLast (g * γ u) =
      Half.factor D.last D.onLast g := by
  have hk := D.last_unitary j (compact_L _ hj)
  let T : Line D.basis := {
    move t := D.last.lift (γ t)
    one v := by rw [U.zero]; exact D.last.one_op v
    add := D.last.axis_mul hk U.zero U.add U.cont (U.conjugate hj)
    strong v := (D.last.strong v).comp U.cont
    phase t := D.onLast (γ t)
    zero := by rw [onLast,U.zero,map_one]; rfl
    cover t := D.tgt _
    Z := pushSource X.V U.Z.val
    lie := by
      rw [pushSource_eq]
      exact SectionTen.Moment.Fock.lie_mem D.howe X.space.g.zero_mem U.Z.prop.1
    diff f L := U.tangent ((L.comp (LinearMap.applyₗ f)).comp (pushSource X.V)) }
  have R : Line.Reflection T := {
    law s t := by
      change D.onLast (γ (s+t)) = D.onLast (γ s) * D.onLast (γ t)
      rw [onLast,onLast,onLast,U.add,map_mul,← pair_mul,one_mul]
    reverse t f := by
      ext x
      exact U.reverse t _
    flip := D.last.lift j
    compact := hk
    conjugate := D.last.axis_reverse hk (U.conjugate hj) }
  refine Half.advance D.last D.onLast g _ (D.tgt g) R u rfl ?_
  change D.onLast (g * γ u) = D.onLast g * D.onLast (γ u)
  rw [onLast,onLast,onLast,map_mul,← pair_mul,one_mul]

end BMSZ.Analysis.Symplectic.DualMotion
