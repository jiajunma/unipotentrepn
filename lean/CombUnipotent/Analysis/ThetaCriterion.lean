import CombUnipotent.Analysis.ThetaFactorTensor

/-!
# A tensor criterion for the descending chain condition

The hypotheses concern one group action, a finite-dimensional defining
module and a tensor operator on the ambient space. The proof constructs
the polynomial, bounds the compact spectrum from the bottom on every
nonzero algebraic subquotient, and chooses one detecting convolution
before any choice of a chain of submodules.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open MeasureTheory Module LinearMap OpenCell.Compact StarExact StarExact.Decay
open QuotientDual Theory.GoodIntegral.Generation BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {G K E V Y I J : Type} [Group G] [Group K] [TopologicalSpace K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup Y] [Module ℂ Y] [Fintype I] [Fintype J]
  {π : G →* (E →L[ℂ] E)} {i : K →* G} {P : Paths Y G J}
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsInvInvariant] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure]

theorem dcc_of_tensor (D : Differential P π)
    (hπ : ∀ x, Continuous fun k ↦ π (i k) x) (had : Admissible dk i π)
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (hw : Preserves i π W)
    (hg : ∀ x ∈ finiteSpace i π, ∃ n, x ∈ spaces D.act W n)
    (s : G →* Module.End ℂ V) (line : I → ℝ → K)
    (a : I → Module.End ℂ V) (b : I → Module.End ℂ E)
    (S : Module.End ℂ V) (T : Module.End ℂ (V →ₗ[ℂ] E)) {m : ℝ} (hm : 0 < m)
    (hp : ∀ i, Direction (line i)) (hl : SmallWords line)
    (hs : weakContinuous (s.comp i))
    (ha : ∀ j, velocity (s.comp i) (line j) (a j))
    (hb : ∀ j x (L : E →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L (π (i (line j t)) x)) (L (b j x)) 0)
    (ht : ∀ j, trace ℂ V (a j) = 0)
    (ho : ∀ j k, trace ℂ V (a j * a k) = if j = k then -(m:ℂ) else 0)
    (hk : ∀ k, Commute (laplace a) (s (i k)))
    (hr : ∀ k, Commute (laplace b) (action i π k))
    (hj : ∀ v, S (S v) = v) (hjk : ∀ k, Commute S (s (i k)))
    (hT : Pointwise T)
    (hG : ∀ g, Commute T (homAction s (action (MonoidHom.id G) π) g))
    (he : T + mirror S T = (2:ℂ) • mixed a b)
    (hM : ∀ M : Parts (π := π) i D, ∀ f ∈ maps V M.val, T f ∈ maps V M.val) :
    WellFounded ((· < ·) : Parts (π := π) i D → _ → Prop) := by
  have := separating (X := E)
  obtain ⟨p,hn,hp'⟩ := finite_relation D (finite_types had hπ) hT hG hw hg
  obtain ⟨c,hc,hc'⟩ := spectral_lower hn
  have hka (j) : Commute (laplace a) (a j) := by
    show laplace a * a j = a j * laplace a
    exact LinearMap.ext ((ha j).intertwine (ha j) (laplace a)
      fun k x ↦ DFunLike.congr_fun (hk k).eq x)
  obtain ⟨R,hR,hR'⟩ := low_compact_value a hm hc ht ho hka (compact_positive dk hs hp ha)
  obtain ⟨κ,hκ,hf,hd⟩ := common_kernel dk hp hl hR
  apply dcc_of_kernel had hκ hf
  intro N M hnm
  obtain ⟨X,_,_,_,⟨F⟩⟩ := factor_exists (show N.val < M.val from hnm)
  have h (k : K) : Respects N.val M.val (action i π k) :=
    ⟨N.prop.2.1 k,M.prop.2.1 k⟩
  let r := F.induced (action i π) h
  let d (j) := F.op (b j)
  let U := (F.hom V).op T
  have hd' (j) : velocity r (line j) (d j) := F.velocity_of_test h M.prop.1 (hb j)
  have hb' (j) : Respects N.val M.val (b j) :=
    ⟨finite_derivative (hb j) N.prop.1 N.prop.2.1,
      finite_derivative (hb j) M.prop.1 M.prop.2.1⟩
  have ht' : Respects (maps V N.val) (maps V M.val) T := ⟨hM N,hM M⟩
  have hcT : ∀ k, Commute T (homAction (s.comp i) (action i π) k) := by
    intro k
    have e : homAction (s.comp i) (action i π) k =
        homAction s (action (MonoidHom.id G) π) (i k) := by
      ext f v
      simp only [homAction_apply,action_apply,MonoidHom.comp_apply,map_inv,MonoidHom.id_apply]
    rw [e]
    exact hG _
  have hU : Polynomial.aeval U p = 0 :=
    (F.hom V).annihilator ht' (fun f hf ↦ hp' f
      (mem_maps.mpr fun v ↦ M.prop.1 (mem_maps.mp hf v)))
  have hfar : weakContinuous r := F.continuous h M.prop.1 hπ
  have hfin : ∀ x, FiniteDimensional ℂ (orbit r x) := F.orbit_finite h M.prop.1
  have hlap : ∀ k, Commute (laplace d) (r k) := F.commute_laplace h hb' hr
  have cs := compact_spectrum dk hp hs hfar ha hd' hfin hlap
  have tb : TensorBounds a d U (mirror S U) c :=
    tensor_bounds hp ha hd' hfin (F.finite_types h M.prop.1 had hπ) hk hlap
      (F.hom_commute _ h ht' hcT) hj hjk (F.hom_cancel he) (hc' U hU)
  obtain ⟨z,hz,hz'⟩ := hR' _ _ _ cs tb
  obtain ⟨x,L,hl'⟩ := hd r d hfar hd' z hz hz'
  refine ⟨F.j x,F.section_mem x,L.comp F.q,?_,hl'⟩
  intro y hy
  rw [LinearMap.comp_apply,(F.kernel _ (hnm.le hy)).mpr hy,map_zero]

end BMSZ.Analysis.SectionTen.HarishChandra
