import CombUnipotent.Theory.GoodPrimitiveFrame

/-! # Registration of the proved primitive tests -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

/-- Only enlarge by tests already justified by proof. -/
def expanded (D : LocalData) : LocalData := {D with
  orbitFrames := fun S ↦ {u | u ∈ D.orbitFrames S ∨ u.PrimitiveTheory} }

variable {D : LocalData} {M : Models}

instance expandedAssumptions [a : LocalAssumptions D] : LocalAssumptions (expanded D) where
  __ := a
  primitive u h := h.elim (a.primitive u) id

def catalog (b : Catalog D M) : Catalog (expanded D) M := fun s z h ↦
  {b s z h with registered := (b s z h).registered}

theorem registered (r : M.Registered D) : M.Registered (expanded D) :=
  ⟨r.categories,r.pairs⟩

theorem smoothness {b : Catalog D M} (h : b.Categories) : (catalog b).Categories := by
  intro s z v
  exact ⟨(h s z v).poly,(h s z v).count,(h s z v).complete,(h s z v).strong,
    (h s z v).derived,(h s z v).lines,(h s z v).twists⟩

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {L : Stages} {c : Coordinates C L} {d : Components C A} {η : d.ContinuousNeg}
  {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

def family (m : Doubled D W c η p hd) : Doubled (expanded D) W c η p hd :=
  {m with
    scope := by
      intro X h
      obtain ⟨r,hr,hu⟩ := m.scope X h
      exact ⟨r,hr,Or.inl hu⟩ }

variable [LocalAssumptions D] (b : Catalog D M)

theorem tests (t : Paint xs) (h : (b.stages.obj t).sig.dim ≤ 1) :
    (frame (b.covers t)).PrimitiveTheory := by
  let k := parameter t
  let q := (b.realForm k).registered
  have hc := GoodOrigin.columns (b.stages.labels t) h
  rw [(frame (b.covers t)).paint (b.stages.labels t)] at hc
  have hP := primitive (S := b.stage k) (b.realForm k).cover h (b.cycles t)
    hc
    (b.point k (E := D) q) (b.input k) (b.chosen k (E := D) q)
  have hA := hP.good (b.input k)
  exact (frame (b.covers t)).of_good (b.input k) ⟨hA.bk,hA.vogan⟩

theorem covered (t : Paint xs) (h : ((catalog b).stages.obj t).sig.dim ≤ 1) :
    ((expanded D).orbitFrames ((catalog b).stages.obj t)).Nonempty :=
  ⟨frame ((catalog b).covers t),Or.inr (tests b t h)⟩

end BMSZ.Theory.GoodPrimitive
