import CombUnipotent.Theory.GoodOscillatorAxes

/-! # Both infinitesimal actions of the actual dual pair -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open Analysis.SectionTen ClassicalSpace

variable {S A : ClassicalGroup} (f : First S A) (hd : A.sig.kind = S.sig.kind.dual)

include hd in
theorem source_generator {δ : ℝ → A.G} (Y : Direction δ) :
    ∃ Z : Model f.l →L[ℂ] Model f.l, ∀ u (L : Model f.l →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L ((rightAction f.Ω) (δ t) u)) (L (Z u)) 0 := by
  obtain ⟨Z,hZ⟩ := real_tangent Y
  let T : Line f.pair.basis := {
    move t := f.Ω.atPoint (1,δ t)
    one v := by rw [Y.zero]; exact f.Ω.one _
    add t s v := by rw [Y.add]; simpa using f.Ω.mul (1,δ t) (1,δ s) v
    strong u := (f.Ω.strong u).comp (continuous_const.prodMk Y.cont)
    phase t := pair f.pair.howe 1 (A.native.defining.data.rep (δ t))
    zero := by rw [Y.zero,map_one]; rfl
    cover t x z := by simpa only [map_one] using f.pair.implements (1,δ t) x z
    Z := pushSource S.V Z.val
    lie := by erw [pushSource_eq]; exact lie_mem f.pair.howe S.space.g.zero_mem Z.prop
    diff u L := hZ ((L.comp (LinearMap.applyₗ u)).comp (pushSource S.V)) }
  exact in_polarization T (fun t ↦ rotations f.pair hd (1,δ t))

include hd in
theorem target_generator {γ : ℝ → S.G} (Y : Direction γ) :
    ∃ Z : Model f.l →L[ℂ] Model f.l, ∀ u (L : Model f.l →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L ((Analysis.Symplectic.target f.Ω).act (γ t) u)) (L (Z u)) 0 := by
  obtain ⟨Z,hZ⟩ := real_tangent Y
  have hi (t : ℝ) : γ (-t) = (γ t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← Y.add,neg_add_cancel,Y.zero])
  let T : Line f.pair.basis := {
    move t := f.Ω.atPoint (γ t,1)
    one v := by rw [Y.zero]; exact f.Ω.one _
    add t s v := by rw [Y.add]; simpa using f.Ω.mul (γ t,1) (γ s,1) v
    strong u := (f.Ω.strong u).comp (Y.cont.prodMk continuous_const)
    phase t := pair f.pair.howe (S.native.defining.data.rep (γ t)) 1
    zero := by rw [Y.zero,map_one]; rfl
    cover t x z := by simpa only [map_one] using f.pair.implements (γ t,1) x z
    Z := pushTarget A.V Z.val
    lie := by erw [pushTarget_eq]; exact lie_mem f.pair.howe Z.prop A.space.g.zero_mem
    diff u L := by
      let B : Module.End ℂ S.V →ₗ[ℂ] ℂ := (L.comp (LinearMap.applyₗ u)).comp
        (LinearMap.llcomp ℂ S.V S.V A.V).flip
      have ht := (hZ B).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
      simp only [Function.comp_def,Pi.neg_apply,hi,map_inv,neg_smul,one_smul] at ht
      erw [pushTarget_eq,lie_apply,LinearMap.zero_comp,zero_sub,map_neg]
      exact ht }
  exact in_polarization T (fun t ↦ rotations f.pair hd (γ t,1))

end BMSZ.Theory.GoodOscillator
