import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.BundleMap
import CombUnipotent.AC.Native

/-! # A common map in the complex bundle groups for Propositions 8.12 and 8.16 -/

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

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
variable [SMulCommClass (Poly V) (Poly W) (Pol ι)]

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
theorem positive_map (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) (m : PolynomialActions s t β a b) :
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    ∃! L : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs, Geometric s t ys xs L hs ht := by
  obtain ⟨L,⟨hl,hL⟩,_⟩ := Joint.positive_map hs ht c m
  have hh := geometric hs ht L hl hL
  exact ⟨_,hh,fun _ hf ↦ unique hs ht (Joint.summand hs ht c) hf hh⟩

/-- On the reduced slice we have equality. On any finite thickening
the difference belongs to the monoid of actual integral classes. -/
def Comparison (s : Cover G Q) (t : Cover H P) (xs : DualPart)
    (b : TargetMove (Poly V) (Poly W) H a) (hs : ClassicalCover s) (ht : ClassicalCover t) :
    Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  ∃ L : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs, Geometric s t ys xs L hs ht ∧
    ∀ {N : Type} [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
      [IsScalarTower ℂ (Poly V) N] [Module.Finite (Poly V) N] {w : G → N →+ N},
      ∀ d : Compatible s w, Mixed.LocallyAlgebraic s (compactOp d) →
      let x := cycle hs ys w
      let y := cycle (dual_classical ht) xs (b.action w)
      let bounded := (Mixed.classes s ys).valid w ∧
        (Mixed.classes (dualCover t) xs).valid (b.action w) ∧
        (∃ n, power (Theta (Poly V) (Poly W) a w) (sliceIdeal P xs) n = ⊥) ∧
        x ∈ Homogeneous.actual (orbitBundles s ys) ∧
        y ∈ Homogeneous.actual (orbitBundles (dualCover t) xs)
      (sliceIdeal Q ys ≤ Module.annihilator (Poly V) N → bounded ∧ y = L x) ∧
      (Mixed.OnSlice Q N → (∃ m, power N (sliceIdeal Q ys) m = ⊥) →
        bounded ∧ (classOrder (orbitBundles (dualCover t) xs)).le y (L x))

omit [Fintype ι] in
theorem comparison (hs : ClassicalCover s) (ht : ClassicalCover t)
    (h : Commutative.Comparison s t xs b) : Comparison s t xs b hs ht := by
  obtain ⟨L,⟨hl,hL,hr,hb⟩,_⟩ := h
  refine ⟨_,geometric hs ht L hl hL,?_⟩
  intro N _ _ _ _ _ w d hd
  constructor
  · intro hi
    obtain ⟨hv,hw,hp,eq⟩ := hr d hd hi
    refine ⟨⟨hv,hw,hp,cycle_actual hs hv,cycle_actual _ hw⟩,?_⟩
    exact (congrArg (extend (dual_classical ht) xs) eq).trans (transfer_extend hs ht L _).symm
  · intro hn hp
    obtain ⟨hv,hw,hq,le⟩ := hb d hd hn hp
    exact ⟨⟨hv,hw,hq,cycle_actual hs hv,cycle_actual _ hw⟩,transfer_le hs ht L le⟩

/-- Simultaneous comparison on the polynomial lift at every regular descent. -/
theorem native (hs : ClassicalCover s) (ht : ClassicalCover t) (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty) :
    ∃ (k : ℕ) (α : (Fin k → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
      (β : (Fin k → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
      letI := (pullback α β).toAlgebra
      letI := (pullback β α).toAlgebra
      ∃ c : Polarized P Q xs α β, Comparison s t xs (Native.action c s t) hs ht := by
  obtain ⟨k,α,β,c,hc⟩ := Commutative.native hs ht hd h hx
  let _ := (pullback α β).toAlgebra
  let _ := (pullback β α).toAlgebra
  exact ⟨k,α,β,c,comparison hs ht hc⟩

end BMSZ.AC.Bundles
