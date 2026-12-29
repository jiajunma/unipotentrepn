import CombUnipotent.AC.ActionPolynomial

/-! # Comparison of any quotient presentation with the descended action -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open LinearMap

/-- The class of the given generator agrees with the class obtained by
coordinatizing its action with the chosen basis. -/
theorem bundle_action {α K η : Type} [Group K] {U : α → Subgroup K} {r : K → η → ℂ}
    (A : Stabilizer.Entry U r) :
    (Stabilizer.bundles U r).bundle A = Stabilizer.ofAction A.regular := by
  let Z : Stabilizer.Entry U r :=
    ⟨A.base,0,1,fun x ↦ ⟨_,Regular.Expression.constant x,fun _ ↦ rfl⟩⟩
  have : Subsingleton Z.space := by change Subsingleton (Fin 0 → ℂ); infer_instance
  let e := Stabilizer.coords A.space
  have h : Stabilizer.Exact A (Stabilizer.entry A.regular) Z := by
    refine ⟨rfl,rfl,⟨e.toLinearMap,0,e.injective,
      fun y ↦ ⟨0,Subsingleton.elim _ _⟩,?_,?_,fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · erw [LinearEquiv.range,ker_zero]
    intro g x
    change e (A.action g x) = e (A.action g (e.symm (e x)))
    rw [e.symm_apply_apply]
  have he := (Stabilizer.bundles U r).bundle_add
    (i := A) (j := Stabilizer.entry A.regular) (k := Z) h
  rw [Stabilizer.bundle_zero Z,add_zero] at he
  exact he.symm

/-- A convenient quotient isomorphism with the prescribed action on lifts. -/
theorem quotient_equiv {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (q : X →ₗ[ℂ] Y) (ho : Function.Surjective q)
    {D : Submodule ℂ X} (he : q.ker = D) :
    ∃ e : (X ⧸ D) ≃ₗ[ℂ] Y, ∀ x, e (D.mkQ x) = q x := by
  subst D
  exact ⟨q.quotKerEquivOfSurjective ho,fun _ ↦ rfl⟩

variable {A : Generator s ys} {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V}

def value (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hf : f ∈ incident P Q A.base j) (hp : Partners s t A.base j f) :
    KGroup (dualCover t) xs :=
  Stabilizer.ofAction (action_regular hs ht hf hp A.regular)

theorem presented (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hf : f ∈ incident P Q A.base j) (hp : Partners s t A.base j f)
    (B : Generator (dualCover t) xs) (hb : B.base = j)
    (q : A.space →ₗ[ℂ] B.space) (ho : Function.Surjective q) (hker : q.ker = relations A f)
    (he : ∀ (k : At (dualCover t) j) (g : At s A.base), s.Matches t f g.val k.val →
        ∀ x, B.atBase hb k (q x) = (t.vacuum k.val * s.vacuum g.val) • q (A.action g x)) :
    (Stabilizer.full (dualCover t) (orbitRanks P xs)).bundle B = value hs ht hf hp := by
  subst j
  obtain ⟨e,he'⟩ := quotient_equiv q ho hker
  rw [show (Stabilizer.full (dualCover t) (orbitRanks P xs)).bundle B = _
    from bundle_action B]
  symm
  apply Stabilizer.ofAction_equiv _ _ e
  intro k x
  obtain ⟨g,hg⟩ := hp k
  obtain ⟨x,rfl⟩ := (relations A f).mkQ_surjective x
  have hh (y) : e (quot A.action f y) = q y := he' y
  change e (action (t := t) A.action hp k (quot A.action f x)) = B.action k (e (quot A.action f x))
  erw [action_apply (t := t) _ hp k g hg,map_smul,hh,hh]
  exact (he k g hg x).symm

theorem universal (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hf : f ∈ incident P Q A.base j) (hp : Partners s t A.base j f)
    {v} (hv : Summand A t j v) : v = value hs ht hf hp := by
  obtain ⟨B,hb,rfl,q,ho,hker,he⟩ := hv.2 f hf
  exact presented hs ht hf hp B hb q ho hker he

end BMSZ.AC.Joint
