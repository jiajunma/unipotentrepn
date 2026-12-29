import CombUnipotent.Howe.AlgebraicAverage

/-!
# A finite-dimensional detector for algebraic subquotients

The same compact convolution detects every strict pair. Consequently
intersection with its finite-dimensional image is strictly increasing
on the whole specified family of invariant subspaces.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap MeasureTheory Moment.Fock QuotientDual StarExact
open scoped Classical

variable {K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] {r : K →* Module.End ℂ X}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]

open OpenCell.Compact
variable [dk.IsMulRightInvariant] [dk.IsInvInvariant]
  (C : Set (Submodule ℂ X)) (hr : weakContinuous r)
  (ho : ∀ x, FiniteDimensional ℂ (orbit r x)) (hf : FiniteTypes r)
  (hC : ∀ U : C, ∀ k x, x ∈ U.val → r k x ∈ U.val)

include hr ho hf hC in
theorem algebraic_detection {κ : K → ℂ} (hκ : Continuous κ) (ht : FiniteKernel κ)
    (hd : ∀ N M : C, N < M → ∃ x ∈ M.val, ∃ l : Dual ℂ X,
      (∀ y ∈ N.val, l y = 0) ∧ (∫ k, κ k * l (r k x) ∂dk) ≠ 0) :
    ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧
      StrictMono (fun M : C ↦ M.val.comap S.subtype) := by
  obtain ⟨S,hS,hs⟩ := finite_orbit_averages (dk := dk) hr ho hf hκ ht
  refine ⟨S,hS,fun N M hnm ↦ lt_iff_le_not_ge.mpr ⟨Submodule.comap_mono hnm.le,?_⟩⟩
  intro hmn
  obtain ⟨x,hx,l,hl,hn⟩ := hd N M hnm
  obtain ⟨y,hy,hw,he⟩ := hs x
  have hg : orbit r x ≤ M.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hC M k x hx
  exact hn ((he l).symm.trans (hl y (hmn (show (⟨y,hy⟩ : S) ∈ M.val.comap S.subtype from hg hw))))

theorem dcc_of_detection
    (h : ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧
      StrictMono (fun M : C ↦ M.val.comap S.subtype)) :
    WellFounded ((· < ·) : C → _ → Prop) := by
  obtain ⟨S,_,hs⟩ := h
  apply (InvImage.wf (fun M : C ↦ finrank ℂ (M.val.comap S.subtype)) (wellFounded_lt (α := ℕ))).mono
  exact fun _ _ e ↦ Submodule.finrank_lt_finrank_of_lt (hs e)

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [SecondCountableTopology K] [T2Space K] [dk.IsOpenPosMeasure]

include hr ho hf hC in
theorem detector_of_tensor (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
    [dk.IsInvInvariant] [dk.IsOpenPosMeasure]
    (s : K →* Module.End ℂ V) (line : I → ℝ → K)
    (a : I → Module.End ℂ V) (b : I → Module.End ℂ X)
    (S : Module.End ℂ V) (T : Module.End ℂ (V →ₗ[ℂ] X)) {m : ℝ} (hm : 0 < m)
    (hp : ∀ i, Direction (line i)) (hl : SmallWords line)
    (hs : weakContinuous s)
    (ha : ∀ j, velocity s (line j) (a j))
    (hb : ∀ j, velocity r (line j) (b j))
    (ht : ∀ j, trace ℂ V (a j) = 0)
    (hor : ∀ j k, trace ℂ V (a j * a k) = if j = k then -(m:ℂ) else 0)
    (hk : ∀ k, Commute (laplace a) (s k))
    (hB : ∀ k, Commute (laplace b) (r k))
    (hj : ∀ v, S (S v) = v) (hjk : ∀ k, Commute S (s k))
    (hT : ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval T p = 0)
    (hG : ∀ k, Commute T (homAction s r k))
    (he : T + mirror S T = (2:ℂ) • mixed a b)
    (hM : ∀ M : C, ∀ f ∈ maps V M.val, T f ∈ maps V M.val) :
    ∃ B : Submodule ℂ X, FiniteDimensional ℂ B ∧
      StrictMono (fun M : C ↦ M.val.comap B.subtype) := by
  obtain ⟨p,hn,hp'⟩ := hT
  obtain ⟨c,hc,hc'⟩ := spectral_lower hn
  have hka (j) : Commute (laplace a) (a j) := by
    show laplace a * a j = a j * laplace a
    exact LinearMap.ext ((ha j).intertwine (ha j) (laplace a)
      fun k x ↦ DFunLike.congr_fun (hk k).eq x)
  obtain ⟨R,hR,hR'⟩ := low_compact_value a hm hc ht hor hka (compact_positive dk hs hp ha)
  obtain ⟨κ,hκ,hf',hd⟩ := common_kernel dk hp hl hR
  apply algebraic_detection (dk := dk) C hr ho hf hC hκ hf'
  intro N M hnm
  obtain ⟨Y,_,_,_,⟨F⟩⟩ := factor_exists (show N.val < M.val from hnm)
  have h (k : K) : Respects N.val M.val (r k) := ⟨hC N k,hC M k⟩
  let ρ := F.induced r h
  let d (i) := F.op (b i)
  let U := (F.hom V).op T
  have hd' (i) : velocity ρ (line i) (d i) := F.derived h (hb i)
  have hb' (i) : Respects N.val M.val (b i) :=
    ⟨(hb i).stable (hC N),(hb i).stable (hC M)⟩
  have ht' : Respects (maps V N.val) (maps V M.val) T := ⟨hM N,hM M⟩
  have hU : Polynomial.aeval U p = 0 :=
    (F.hom V).annihilator ht' fun f _ ↦ DFunLike.congr_fun hp' f
  have hfar : weakContinuous ρ := F.weak hr h
  have hfin : ∀ y, FiniteDimensional ℂ (orbit ρ y) := F.locally_finite ho h
  have hlap : ∀ k, Commute (laplace d) (ρ k) := F.commute_laplace h hb' hB
  have cs := compact_spectrum dk hp hs hfar ha hd' hfin hlap
  have tb : TensorBounds a d U (mirror S U) c :=
    tensor_bounds hp ha hd' hfin (F.finite_tests hr ho hf h dk) hk hlap
      (F.hom_commute _ h ht' hG) hj hjk (F.hom_cancel he) (hc' U hU)
  obtain ⟨z,hz,hz'⟩ := hR' _ _ _ cs tb
  obtain ⟨x,L,hl'⟩ := hd ρ d hfar hd' z hz hz'
  refine ⟨F.j x,F.section_mem x,L.comp F.q,?_,hl'⟩
  intro y hy
  rw [LinearMap.comp_apply,(F.kernel _ (hnm.le hy)).mpr hy,map_zero]

end BMSZ.Analysis.SectionTen.HarishChandra
