import CombUnipotent.Howe.AlgebraicRange

/-!
# Common simple algebraic target and isomorphism of the two inputs
-/

noncomputable section
namespace BMSZ.AC.Model.AlgebraicJoint
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y} {R : HC s U}
  (f : Z.AlgebraicJoint M N) (g : Z.AlgebraicJoint R N)

theorem coincidence (hc : Z.AlgebraicColumns)
    (hn : N.Irreducible) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ x u, x ≠ 0 ∧ u ≠ 0 ∧ ∀ p, f.val p x = g.val p u := by
  obtain ⟨C⟩ := f.column hc hf g
  have he := f.common_range C g inf_le_left inf_le_right hn hf hg
  obtain ⟨x,u,heq,hne⟩ : ∃ x u, f.val C.v x = g.val C.v u ∧ f.val C.v x ≠ 0 := by
    have h : f.val C.v ≠ 0 := by
      intro h
      apply C.survives
      exact ⟨h,LinearMap.range_eq_bot.mp (he.symm.trans (LinearMap.range_eq_bot.mpr h))⟩
    obtain ⟨x,hx⟩ := not_forall.mp (mt LinearMap.ext h)
    obtain ⟨u,hu⟩ := he.le (LinearMap.mem_range_self _ x)
    exact ⟨x,u,hu.symm,hx⟩
  obtain ⟨e,he⟩ := C.sourceTest X M
  obtain ⟨k,hk⟩ := C.sourceTest U R
  have ha (p) : f.val p (e x) = g.val p (k u) := by
    rw [← f.on_source (C := C) he,← g.on_source (C := C) hk]
    exact f.propagate C g inf_le_left inf_le_right heq p
  have hz : f.val C.v (e x) ≠ 0 := by
    rw [← f.on_source (C := C) he,C.left_fixed]
    exact hne
  exact ⟨_,_,fun h ↦ hz (by rw [h,map_zero]),fun h ↦ hz (by rw [ha,h,map_zero]),ha⟩

theorem source_iso (hc : Z.AlgebraicColumns)
    (hm : M.Irreducible) (hn : N.Irreducible) (hr : R.Irreducible)
    (hf : f ≠ 0) (hg : g ≠ 0) : M.Isomorphic R := by
  obtain ⟨x,u,hx,hu,h⟩ := f.coincidence g hc hn hf hg
  let S := (f.val.flip.comp (LinearMap.fst ℂ X U)).eqLocus
    (g.val.flip.comp (LinearMap.snd ℂ X U))
  have hs (x u) : (x,u) ∈ S ↔ ∀ p, f.val p x = g.val p u :=
    ⟨fun e ↦ DFunLike.congr_fun e,fun e ↦ LinearMap.ext e⟩
  have a : ∀ k x u, (x,u) ∈ S → (M.K k x,R.K k u) ∈ S := by
    intro k v w h
    apply (hs _ _).mpr
    intro p
    simpa only [f.laws.source,g.laws.source,inv_inv] using (hs _ _).mp h (a k⁻¹ p)
  have d : ∀ A x u, (x,u) ∈ S → (M.D A x,R.D A u) ∈ S := by
    intro A v w h
    apply (hs _ _).mpr
    intro p
    simpa only [f.laws.sourceLie,g.laws.sourceLie,neg_inj] using (hs _ _).mp h (Z.omega A p)
  have hp : S ≠ ⊤ := by
    intro e
    apply hx
    apply f.separates hm hf
    intro p
    rw [(hs x 0).mp (e.symm ▸ Submodule.mem_top) p,map_zero]
  let D : HC.Relation M R := ⟨S,a,d,hp,⟨x,u,(hs _ _).mpr h,hx⟩,⟨x,u,(hs _ _).mpr h,hu⟩⟩
  obtain ⟨e,he,_⟩ := D.graph hm hr
  exact ⟨e,he⟩

end BMSZ.AC.Model.AlgebraicJoint
