import CombUnipotent.Theory.MixedParameterRealized

/-! # Using the verified type A inputs on the original catalog -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Verified
open TypeAPacket

variable {D : LocalData} {M : Models}

def catalog (b : Catalog D M) : Catalog (TypeAPacket.verified D) M := fun s z h ↦
  {b s z h with registered := (b s z h).registered}

theorem registration (r : M.Registered D) : M.Registered (TypeAPacket.verified D) :=
  ⟨r.categories,r.pairs⟩

theorem categories {b : Catalog D M} (h : b.Categories) : (catalog b).Categories := by
  intro s z v
  exact ⟨(h s z v).poly,(h s z v).count,(h s z v).complete,(h s z v).strong,
    (h s z v).derived,(h s z v).lines,(h s z v).twists⟩

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {L : Stages} {c : Coordinates C L} {d : Components C A} {η : d.ContinuousNeg}
  {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

def family (m : Doubled D W c η p hd) : Doubled (TypeAPacket.verified D) W c η p hd :=
  {m with scope := m.scope}

variable [LocalAssumptions D] {b : Catalog D M} {r : M.Registered D}
  {u : Catalog.Pairs M} {a : SmoothCategory (M.representatives r.stable) (b.charts r)}
  {d : Components (b.charts r) (M.representatives r.stable)}

theorem rows (l : b.Local r u a d) : (catalog b).Local (registration r) u a d where
  constants := l.constants
  actions := l.actions
  origin t h := by
    obtain ⟨i⟩ := l.origin t h
    exact ⟨⟨i.tests,i.registered,i.read⟩⟩
  tiny := l.tiny
  doubled t h := ⟨family (l.doubled t h).some⟩

theorem realized (v : b.Realized r) : (catalog b).Realized (registration r) where
  smooth := categories v.smooth
  pairs := v.pairs
  spaces := v.spaces
  rows := rows v.rows

theorem unchanged (k : Key) : intrinsic (catalog b) k = intrinsic b k := rfl

end Verified

end BMSZ.Theory.MixedParameter
