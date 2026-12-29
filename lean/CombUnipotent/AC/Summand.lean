import CombUnipotent.AC.Presentation

/-! # The class at a pair of representatives for all stabilizer modules -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {j : (orbitRanks P xs).points} {f f' : W →ₗ[ℂ] V}

variable {A : Generator s (DualPart.momentDescent xs (finrank ℂ V))}

theorem independent (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) (hf : f ∈ incident P Q A.base j)
    (hf' : f' ∈ incident P Q A.base j) :
    value hs ht hf (partners s t c hf) = value hs ht hf' (partners s t c hf') := by
  obtain ⟨g,hg⟩ := transitive s c hf hf'
  have h : Sends s t f f' g.val 1 := by
    intro v
    rw [map_one,hg]
    rfl
  exact Stabilizer.ofAction_equiv _ _ (equivalence A.action h)
    (action_transport A.action _ _ h)

theorem value_summand (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) (hf : f ∈ incident P Q A.base j) :
    Summand A t j (value hs ht hf (partners s t c hf)) := by
  refine ⟨fun h ↦ (h ⟨f,hf⟩).elim,fun y hy ↦ ?_⟩
  let hp := partners s t c hy
  let r := action_regular hs ht hy hp A.regular
  let e := Stabilizer.coords (Space A.action y)
  let q := e.toLinearMap.comp (quot A.action y)
  refine ⟨Stabilizer.entry r,rfl,independent hs ht c hf hy,q,
    e.surjective.comp (relations A y).mkQ_surjective,?_,?_⟩
  · change (e.toLinearMap.comp (relations A y).mkQ).ker = relations A y
    erw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
      Submodule.ker_mkQ]
  intro k g hg x
  change e (action (t := t) A.action hp k (e.symm (e (quot A.action y x)))) =
    (t.vacuum k.val * s.vacuum g.val) • e (quot A.action y (A.action g x))
  erw [e.symm_apply_apply,action_apply (t := t) _ hp k g hg,map_smul]

/-- For each generator the quotient specifies a unique class, even if
the incidence set is empty. -/
theorem summand (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) : SingleValue s t xs := by
  intro A j
  by_cases hi : (incident P Q A.base j).Nonempty
  · obtain ⟨f,hf⟩ := hi
    exact ⟨_,value_summand hs ht c hf,fun _ h ↦ universal hs ht hf (partners s t c hf) h⟩
  exact ⟨0,⟨fun _ ↦ rfl,fun f hf ↦ (hi ⟨f,hf⟩).elim⟩,fun _ h ↦ h.1 hi⟩

end BMSZ.AC.Joint
