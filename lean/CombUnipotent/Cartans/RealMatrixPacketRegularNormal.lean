import CombUnipotent.Cartans.RealMatrixPacketRegularAtoms

/-! # Real and cross actions on regular Langlands triples for a Cartan quotient -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (T : OrbitTable G)

open CartanB CartanB.Langlands

/-- A realization of (4.3) before taking the quotient. Each Cartan
carries all its triples. Its real Weyl group acts on the left of the frame,
and the cross action changes the frame on the right by the inverse. -/
structure RealLabels (M : T.Chambers) (L : Type) [AddCommGroup L] where
  J : Type
  H : J → Type
  [group : ∀ t, Group (H t)]
  weight : ∀ t, Atom.Weights L (H t)
  X : J → Type
  param (t : J) : X t ↪ Atom.Parameter (weight t)
  N : J → Type
  [groupN : ∀ t, Group (N t)]
  [finite : ∀ t, Fintype (N t)]
  [act : ∀ t, MulAction (N t) (X t)]
  [cross : ∀ t, MulAction T.ambient (X t)]
  [commute : ∀ t, SMulCommClass (N t) T.ambient (X t)]
  point (t : J) : X t → T.Space
  quotient (t : J) (x y : X t) : point t x = point t y ↔ ∃ n : N t, n • x = y
  equivariant (t : J) (w : T.ambient) (x : X t) :
    point t (w • x) = T.shift w (point t x)
  torus : T.C → J
  seed (i : T.C) : X (torus i)
  origin (i : T.C) : point (torus i) (seed i) = T.start i
  normal (i : T.C) : N (torus i) →* Langlands.N (M i).t (M i).s (M i).r (M i).A
  faithful (i : T.C) : Function.Injective (normal i)
  read (i : T.C) : (weight (torus i)).W →
    SignedPerm (Axis (M i).t (M i).s (M i).r (M i).A)
  mark (i : T.C) : read i (param _ (seed i)).frame = (M i).q
  left (i : T.C) (n : N (torus i)) (x : X (torus i)) :
    read i (param _ (n • x)).frame = realIncl (normal i n) * read i (param _ x).frame
  right (i : T.C) (w : T.ambient) (x : X (torus i)) :
    read i (param _ (w • x)).frame = read i (param _ x).frame * (M i).right w⁻¹

attribute [instance] RealLabels.group RealLabels.groupN RealLabels.finite
  RealLabels.act RealLabels.cross RealLabels.commute

end BMSZ.Counting.Cartans.OrbitTable
