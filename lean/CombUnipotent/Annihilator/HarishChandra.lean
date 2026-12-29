import CombUnipotent.Cartans.RealParameterAnnihilator
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Real groups in Counting §4

Use real left invariant derivations for differentials. Both the real group and
the connected complex group have smooth group structures. The Lie algebra of
the latter is equipped with its complex Lie structure. The homomorphism ι may
kill central directions. Its image on Lie algebras must be a real form.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical LieGroup Manifold ContDiff

/-- A finite-dimensional real Lie group. The dimension witness for derivations
is explicit so the representation-theoretic statements need no choice of chart. -/
structure SmoothGroup where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [hausdorff : T2Space G]
  [second : SecondCountableTopology G]
  [continuous : IsTopologicalGroup G]
  E : Type
  [norm : NormedAddCommGroup E]
  [scalar : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [charted : ChartedSpace E G]
  [smooth : LieGroup 𝓘(ℝ,E) ∞ G]
  [manifold : IsManifold 𝓘(ℝ,E) ∞ G]
  [finite_lie : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ,E) G)]

attribute [instance] SmoothGroup.group SmoothGroup.topology SmoothGroup.hausdorff
  SmoothGroup.second SmoothGroup.continuous SmoothGroup.norm SmoothGroup.scalar
  SmoothGroup.finite SmoothGroup.charted SmoothGroup.smooth SmoothGroup.manifold
  SmoothGroup.finite_lie

namespace SmoothGroup
variable (A B : SmoothGroup)

abbrev lie := LeftInvariantDerivation 𝓘(ℝ,A.E) A.G
abbrev Test := C^∞⟮𝓘(ℝ,A.E), A.G; ℝ⟯

/-- A smooth map preserving one, together with its differential on derivations. -/
structure Map (A B : SmoothGroup) where
  hom : A.G →* B.G
  smooth : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,B.E) ∞ hom
  diff : A.lie →ₗ⁅ℝ⁆ B.lie
  chain (X : A.lie) (f : B.Test) :
    diff X f 1 = X (f.comp ⟨hom,smooth⟩) 1

/-- Complex matrix coefficient differentiated by a real left invariant field. -/
def Differential (X : A.lie) (f : A.G → ℂ) (z : ℂ) : Prop :=
  ∃ u v : A.Test, (∀ g, f g = (u g : ℂ) + Complex.I * v g) ∧
    z = (X u 1 : ℂ) + Complex.I * X v 1

/-- The connected derived group. -/
abbrev derived := commutator (Subgroup.connectedComponentOfOne A.G)

end SmoothGroup

/-- A complex Lie algebra with its standard enveloping algebra. -/
structure LieData where
  L : Type
  [ring : LieRing L]
  [algebra : LieAlgebra ℂ L]
  [finite : FiniteDimensional ℂ L]

attribute [instance] LieData.ring LieData.algebra LieData.finite

namespace LieData
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (D : LieData)

abbrev U := UniversalEnvelopingAlgebra ℂ D.L

def gen : D.L →ₗ[ℂ] D.U := (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

def Reductive := LieAlgebra.radical ℂ D.L = LieAlgebra.center ℂ D.L

/-- The exponential of an adjoint-nilpotent operator, written as a finite sum. -/
def exponential (p : D.L × ℕ) : Module.End ℂ D.L :=
  ∑ i ∈ Finset.range p.2, ((i.factorial : ℂ)⁻¹) • (LieAlgebra.ad ℂ D.L p.1)^i

/-- The connected adjoint group in its presentation by root subgroups.
In a reductive complex Lie algebra these exponentials generate Int(𝔤). -/
def Inner (f : Module.End ℂ D.L) : Prop :=
  ∃ l : List (D.L × ℕ), (∀ p ∈ l, (LieAlgebra.ad ℂ D.L p.1)^p.2 = 0) ∧
    (l.map D.exponential).prod = f

/-- A real Lie map to a complex Lie algebra. -/
structure RealMap (A : SmoothGroup) (D : LieData) where
  map : A.lie →+ D.L
  scalar (t : ℝ) (x) : map (t • x) = (t : ℂ) • map x
  bracket (x y) : map ⁅x,y⁆ = ⁅map x,map y⁆

/-- A real subspace S of a complex vector space is a real form if the sum
of S and iS is direct and exhaustive. This formulation allows a kernel. -/
def RealForm (S : Set D.L) : Prop :=
  Function.Bijective (fun p : S × S ↦ p.1.val + Complex.I • p.2.val)

end LieData

/-- Real group, complexified Lie algebra and differentiated conjugation on
every component. No connectedness or linearity is assumed for A.G. -/
structure RealFormData (A : SmoothGroup) (D : LieData) where
  j : LieData.RealMap A D
  inj : Function.Injective j.map
  form : D.RealForm (Set.range j.map)
  conjugation : A.G → SmoothGroup.Map A A
  conjugates (g x) : (conjugation g).hom x = g * x * g⁻¹
  ad : Representation ℂ A.G D.L
  differential (g X) : ad g (j.map X) = j.map ((conjugation g).diff X)
  twist : A.G → D.U ≃ₐ[ℂ] D.U
  on_gen (g X) : twist g (D.gen X) = D.gen (ad g X)

variable {A : SmoothGroup} {D : LieData}

/-- The finite-centre convention for Harish-Chandra's class. Innerness is
required for every component, including elements outside the identity component. -/
structure HarishChandraClass (F : RealFormData A D) : Prop where
  reductive : D.Reductive
  components : Finite (ConnectedComponents A.G)
  centre : Finite (Subgroup.center A.derived)
  inner (g : A.G) : D.Inner (F.ad g)

/-- The real-group scope of Counting §4. The target has a complex Lie structure
on its real Lie algebra. Its dimension can be smaller in central directions. -/
structure RealSetting (F : RealFormData A D) where
  hc : HarishChandraClass F
  C : SmoothGroup
  connected : ConnectedSpace C.G
  complex : LieData
  reductive : complex.Reductive
  identify : LieData.RealMap C complex
  bijective : Function.Bijective identify.map
  ι : SmoothGroup.Map A C
  central : ∀ X, ι.diff X = 0 → X ∈ LieAlgebra.center ℝ A.lie
  form : complex.RealForm (Set.range (fun X ↦ identify.map (ι.diff X)))
  K : SmoothGroup
  includeK : SmoothGroup.Map K A
  compact : CompactSpace K.G
  inj : Function.Injective includeK.hom
  maximal : ∀ U : Subgroup A.G, IsCompact (U : Set A.G) →
    includeK.hom.range ≤ U → U ≤ includeK.hom.range

/-- Finite generation over the enveloping algebra. -/
def Generated {R : Type} [Ring R] [Algebra ℂ R] (M : Fibre R) : Prop :=
  ∃ s : Finset M.V, Submodule.span ℂ {x | ∃ (u : R) (v : M.V), v ∈ s ∧ M.d u v = x} = ⊤

/-- Algebraic Harish-Chandra modules. The differential and the compatibility
of the two actions are stated separately. Matrix coefficients test smoothness
on the finite-dimensional compact subrepresentations. -/
structure HCModule {F : RealFormData A D} (S : RealSetting F) where
  M : Fibre D.U
  action : Representation ℂ S.K.G M.V
  generated : Generated M
  locallyFinite (v : M.V) : (Submodule.span ℂ (Set.range fun k ↦ action k v)).FG
  admissible (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (δ : Representation ℂ S.K.G V) [δ.IsIrreducible] :
    FiniteDimensional ℂ (δ.IntertwiningMap action)
  differential (v : M.V) (l : Dual ℂ M.V) (X : S.K.lie) :
    S.K.Differential X (fun k ↦ l (action k v))
      (l (M.d (D.gen (F.j.map (S.includeK.diff X))) v))
  compatible (k r v) :
    action k (M.d r v) = M.d (F.twist (S.includeK.hom k) r) (action k v)

/-- Simplicity for the pair includes stability under the full maximal compact. -/
def HCModule.Simple {F : RealFormData A D} {S : RealSetting F} (X : HCModule S) : Prop :=
  Nontrivial X.M.V ∧ ∀ U : Submodule ℂ X.M.V,
    (∀ r, ∀ v ∈ U, X.M.d r v ∈ U) → (∀ k, ∀ v ∈ U, X.action k v ∈ U) → U = ⊥ ∨ U = ⊤

end BMSZ.Counting.Continuation.AV
