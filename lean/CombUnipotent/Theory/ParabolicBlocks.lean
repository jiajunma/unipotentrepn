import CombUnipotent.Theory.ParabolicHalf
import CombUnipotent.Theory.ParabolicDouble

/-! # From ordinary blocks and section models to the parabolic input -/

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
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R V : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace
open Orthogonal
variable {i : G →* T.G s z} {A : Stage} {w : Position C A s z}
variable {r : Sheet D (C.Residual xs s z)}
namespace BlockData

/-- Ordinary induction with a single constituent on each
required restriction, before comparison of characters. -/
inductive Models (u : AmbientInduction D C h z L) : Prop where
  | direct {P : WallProduct} {q : Standards P} {e : EvaluationData q}
      {G M : Type} [Group G] [Group M] {i : G →* T.G s z}
      {b : BlockData u e (C.Residual xs s z) (C.Unip xs s z) M i}
      (d : Direct b) (ht : twists (good xs s) s = 1)
      (hc : Connected D (C.Unip xs s z) xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
  | double {P : WallProduct} {q : Standards P} {e : EvaluationData q}
      {M : Type} [Group M] {A : Stage} {w : Position C A s z}
      {p : Sheet D (C.Unip xs s z)} {r : Sheet D (C.Residual xs s z)}
      {b : BlockData u e r.sub p.sub M (specialMap w)}
      (d : Double p r b) (ht : twists (good xs s) s = 2)
      (hc : Connected D p.sub xs s z .I)
      (hr : Connected D r.sub (good xs s) s (reduced xs s z) .I)
  | oriented {P : WallProduct} {q : Standards P} {e : EvaluationData q}
      {M : Type} [Group M] {A : Stage} {w : Position C A s z}
      {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}
      {b : BlockData u e (C.Residual xs s z) {y // a.first y} M (specialMap w)}
      (d : HalfFlag p a b) (ht : TwoOrbits xs s)
      (hc : Connected D {y // a.first y} xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
      (len : ∀ x v, GoodCoinvariant.Length b.p.target.category (d.ind x v).Y)

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan in
theorem Models.cases (d : Models u) : TraceCases u := by
  cases d with
  | direct m ht hc hr => exact m.cases ht hc hr
  | double m ht hc hr => exact m.cases ht hc hr
  | oriented m ht hc hr len => exact m.cases ht hc hr len

structure Family (D : LocalData) [Fact (LocalData.CliffordOn D)] (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) : Prop where
  outside : ¬Fits xs s z → Whole D (C.Unip xs s z) xs s z
  pure : Fits xs s z → OrbitInput xs (root s) → Full D (C.Unip xs s z) xs s z
  mixed : Fits xs s z → ¬OrbitInput xs (root s) →
    ∃ (L : BMSZ.Theory.A.Linear) (b : ParabolicFamily D C h z L), b.Registered ∧ Models b.ambient

theorem Family.input (d : Family D C h z) : ParabolicInput D C h z := by
  apply Parabolics.input
  refine ⟨d.outside,d.pure,?_⟩
  intro hf hn
  obtain ⟨L,b,r,m⟩ := d.mixed hf hn
  exact ⟨L,b,r,m.cases⟩

end BlockData
end Langlands

end BMSZ.Theory
