import CombUnipotent.AC.BundleCycle

/-! # The geometric map with complex coefficients on the actual orbit family -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable (hs : ClassicalCover s) (ht : ClassicalCover t)
  (L : KGroup s ys →+ KGroup (dualCover t) xs)

theorem transfer_extend (x : KGroup s ys) :
    transferComplex hs ht L (extend hs ys x) = extend (dual_classical ht) xs (L x) := by
  rw [extend_pure,extend_pure,transferComplex_tmul,(transfer_formula hs ht L).mpr rfl]

/-- A comparison on integral classes suffices for the complex order.
The positive difference retains an integral effective representative. -/
theorem transfer_le {x : KGroup s ys} {y : KGroup (dualCover t) xs} (h : y ≤ L x) :
    (classOrder (orbitBundles (dualCover t) xs)).le (extend (dual_classical ht) xs y)
      (transferComplex hs ht L (extend hs ys x)) := by
  rw [transfer_extend]
  exact extend_le _ h

def Geometric (s : Cover G Q) (t : Cover H P) (ys xs : DualPart)
    (L : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs) (hs : ClassicalCover s)
    (ht : ClassicalCover t) : Prop :=
  (∀ x ∈ Homogeneous.actual (orbitBundles s ys),
    L x ∈ Homogeneous.actual (orbitBundles (dualCover t) xs)) ∧
  (∀ x y, (classOrder (orbitBundles s ys)).le x y →
    (classOrder (orbitBundles (dualCover t) xs)).le (L x) (L y)) ∧
  ∀ E : onOrbit s ys,
    ∃ u : (orbitRanks P xs).points → (orbitBundles (dualCover t) xs).K,
      (∀ j, OrbitSummand ht (E.fibre (classical_family _ hs)) j (u j)) ∧
      L (pureBundle (orbitBundles s ys) E) = ∑ j, (1 : ℂ) ⊗ₜ[ℤ] u j

theorem geometric (hl : Monotone L) (hL : OnGenerators L) :
    Geometric s t ys xs (transferComplex hs ht L) hs ht := by
  refine ⟨fun _ ↦ transferComplex_actual hs ht L hl,
    fun _ _ ↦ transferComplex_order hs ht L hl,fun E ↦ ?_⟩
  obtain ⟨u,hu,eq⟩ := (transfer_generators hs ht L).mp hL E
  refine ⟨u,hu,?_⟩
  change transferComplex hs ht L ((1 : ℂ) ⊗ₜ[ℤ] (orbitBundles s ys).bundle E) = _
  rw [transferComplex_tmul,eq,TensorProduct.tmul_sum]

/-- Complex linear maps are determined on the classes of single bundles. -/
theorem map_ext {f g : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs}
    (h : ∀ E : onOrbit s ys,
      f (pureBundle (orbitBundles s ys) E) = g (pureBundle (orbitBundles s ys) E)) : f = g := by
  let m := TensorProduct.mk ℤ ℂ (orbitBundles s ys).K 1
  have eq : (f.restrictScalars ℤ).comp m = (g.restrictScalars ℤ).comp m :=
    class_ext (P := orbitBundles s ys) h
  have hx (x : (orbitBundles s ys).K) :
      f ((1 : ℂ) ⊗ₜ[ℤ] x) = g ((1 : ℂ) ⊗ₜ[ℤ] x) := LinearMap.congr_fun eq x
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ha hb => rw [map_add,map_add,ha,hb]
  | tmul a x =>
    have ha : a ⊗ₜ[ℤ] x = a • ((1 : ℂ) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ha,map_smul,map_smul,hx]

theorem unique (hu : Joint.SingleValue s t xs)
    {f g : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs}
    (hf : Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs f hs ht)
    (hg : Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs g hs ht) : f = g := by
  apply map_ext
  intro E
  obtain ⟨u,hu',he⟩ := hf.2.2 E
  obtain ⟨v,hv,he'⟩ := hg.2.2 E
  have eq : u = v := by
    funext j
    apply (classicalOrder (dual_classical ht) xs).injective
    exact (hu _ j).unique ((summand_iff ht _ _ _).mp (hu' j)) ((summand_iff ht _ _ _).mp (hv j))
  rw [he,he',eq]

end BMSZ.AC.Bundles
