import CombUnipotent.Theory.WavefrontChain

/-! # Uniqueness on a tower before the wavefront comparison -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X Y : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

variable {T : Tower} {C : Charts T} {W : Tensors T} {p : Paint xs}

variable (b : GoodTower.Coordinates C L) (h : Covers L)

include b h

theorem Prefix.unique {X Y : Smooth (L.obj p)}
    (hx : Prefix W C L p X) (hy : Prefix W C L p Y) : Equivalent X Y := by
  induction xs with
  | nil => exact same_origin (h p) (Stage.empty_size (L.labels p).rows) hx.series hy.series
  | cons x xs ih =>
    by_cases hd : (L.obj p).sig.dim ≤ 1
    · exact same_origin (h p) hd hx.series hy.series
    have hn : 2 ≤ (L.obj p).sig.dim := by omega
    rw [Prefix] at hx hy
    obtain ⟨X₀,t,ht,ct,wt,et⟩ := hx.2 hn
    obtain ⟨Y₀,v,hv,cv,wv,ev⟩ := hy.2 hn
    obtain ⟨i,hi⟩ := common_oscillator (t := t) (v := v)
      (wt (b.out p) (b.src p)) (wv (b.out p) (b.src p))
    exact et.trans ((lift_equivalent hi ct cv (ih ht hv)).trans ev.symm)

theorem Prefix.registered_unique {D' : LocalData}
    [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)]
    [Fact (LocalData.CharacterActionOn D')] [Fact (LocalData.PrimitiveOn D')]
    (r : RegisteredPlan (W.bind C D) L) (r' : RegisteredPlan (W.bind C D') L) :
    Equivalent (r.plan.rep p) (r'.plan.rep p) :=
  Prefix.unique b h (Prefix.registered r p) (Prefix.registered r' p)

end BMSZ.Theory.WavefrontRow
