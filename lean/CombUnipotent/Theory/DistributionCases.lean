import CombUnipotent.Theory.DistributionWall
import CombUnipotent.Theory.DistributionDet
import CombUnipotent.Theory.ParabolicTable

/-! # The three restriction cases for ordinary parabolic models -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {u : AmbientInduction D C h z L}

/-- In the second case restriction of the inducing class is only
needed once freeness is known. The reduction argument supplies
freeness from the good-parity count. -/
inductive TraceCases (b : AmbientInduction D C h z L) : Prop where
  | single {P : WallProduct} {s₀ : Standards P} {e : EvaluationData s₀}
      {M G : Type} [Group M] [Group G] (ht : twists (good xs s) s = 1)
      (hc : Connected D (C.Unip xs s z) xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
      (d : Branch b e (R := C.Residual xs s z) Eq M G)
      (k : ∀ x y, d.Model x y y)
  | double {P : WallProduct} {s₀ : Standards P} {e : EvaluationData s₀}
      {M G : Type} [Group M] [Group G] (ht : twists (good xs s) s = 2)
      (p : Sheet D (C.Unip xs s z)) (q : Sheet D (C.Residual xs s z))
      (hc : Connected D p.sub xs s z .I)
      (hr : Connected D q.sub (good xs s) s (reduced xs s z) .I)
      (d : Branch b e (R := q.sub) p.system.lies M G)
      (k : (∀ v, q.system.det v ≠ v) → ∀ x v y, q.system.lies v y → d.Model x v y)
      (t : DetModels b p q)
  | oriented {P : WallProduct} {s₀ : Standards P} {e : EvaluationData s₀}
      {M G : Type} [Group M] [Group G] (ht : TwoOrbits xs s) (p : Sheet D (C.Unip xs s z))
      (a : p.system.Oriented) (hc : Connected D {y // a.first y} xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
      (d : Branch b e (R := C.Residual xs s z)
        (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val) M G)
      (k : ∀ x y, d.Model x y y)

omit hNormalizedCenter hInducedSupport in
theorem TraceCases.agreement (k : TraceCases u) (test : u.Tested) :
    CharacterAgreement u := by
  cases k with
  | single ht hc hr d z =>
    exact .single ht hc hr d.wall (fun x y ↦ d.agrees (z x y))
  | double ht p q hc hr d z t =>
    exact .double ht p q hc hr d.wall (fun f x v y w ↦ d.agrees (z f x v y w)) (t.identity test)
  | oriented ht p a hc hr d z =>
    exact .oriented ht p a hc hr d.wall (fun x y ↦ d.agrees (z x y))

/-- Mixed inputs are actual parabolic models on restriction, with
the ordinary trace rule before any cut of the coherent spaces. -/
structure Parabolics (D : LocalData) [Fact (LocalData.CliffordOn D)] (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) : Prop where
  outside : ¬Fits xs s z → Whole D (C.Unip xs s z) xs s z
  pure : Fits xs s z → OrbitInput xs (root s) → Full D (C.Unip xs s z) xs s z
  mixed : Fits xs s z → ¬OrbitInput xs (root s) →
    ∃ (L : A.Linear) (b : ParabolicFamily D C h z L), b.Registered ∧ TraceCases b.ambient

theorem Parabolics.input (t : Parabolics D C h z) : ParabolicInput D C h z := by
  refine ⟨t.outside,t.pure,?_⟩
  intro hf hn
  obtain ⟨L,b,d,k⟩ := t.mixed hf hn
  exact ⟨L,b,d,k.agreement (b.tested d)⟩

end Langlands

end BMSZ.Theory
