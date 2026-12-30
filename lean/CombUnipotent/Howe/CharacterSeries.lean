import CombUnipotent.Howe.CharacterCuts
import CombUnipotent.Howe.CharacterSteps
import CombUnipotent.Howe.FullSmooth
import CombUnipotent.Theory.DistributionCoordinates
import CombUnipotent.Theory.FinePureChart
import CombUnipotent.Theory.WavefrontColumnTestSpace

/-! # Composition series in a character space on the group of the given action -/

noncomputable section
namespace BMSZ.Theory.CharacterSpace
open BMSZ.Analysis.SectionTen.InductionStep ClassicalGroup
open BMSZ.Theory.InducedUnitary BMSZ.Theory.UnitaryLift
open BMSZ.Howe.SmoothTower
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images (embedded_chains)
open WavefrontRow.Incidence.Germs.Column (testFunctions)
open Langlands (pull)

variable {G : Type} [Group G] {A : CharacterSpace G} {R : ClassicalGroup}

/-- Descend on images in the original action. Every cut and every quotient
is taken on this very group, including when it is a proper subgroup. -/
theorem length_of_chains (c : FinePure.Category A) {X : Action G} (a : X ∈ A.cw)
    (asc : ACC (operators X))
    (desc : WellFounded ((· < ·) : Invariant (operators X) → _ → Prop)) :
    GoodCoinvariant.Length A.category X := by
  let L (N : Invariant (operators X)) :=
    ∀ Y : Action G, Y ∈ A.cw →
      ∀ f : Y.V →L[ℂ] X.V, Y.Intertwines X f →
        Topology.IsClosedEmbedding f → f.toLinearMap.range = N.val →
          GoodCoinvariant.Length A.category Y
  have h : ∀ N, L N := by
    intro N
    refine desc.induction N ?_
    intro M ih Y b f e k r
    rcases subsingleton_or_nontrivial Y.V with h | h
    · exact .zero h
    · obtain ⟨N, hn⟩ := maximal_exists (embedded_chains f e k asc desc).1
      obtain ⟨U, Z, ⟨t⟩, hs⟩ := maximal_exact Y N.val N.prop.1 N.prop.2 hn
      have u := c.closed t b
      have z := c.quotient t b
      have v : U.Intertwines X (f.comp t.i) :=
        fun g x ↦ (congrArg f (t.inc g x)).trans (e g (t.i x))
      let i : Topology.IsClosedEmbedding (f.comp t.i) := k.comp t.closed
      let K : Invariant (operators X) := ⟨_, range_invariant _ v i⟩
      have hK : K < M := by
        change K.val < M.val
        exact (strict_step f k.injective t hs).trans_eq r
      exact .step u b z t hs (ih K hK U u _ v i rfl)
  exact h (whole _) X a (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)
    Topology.IsClosedEmbedding.id LinearMap.range_id

/-- Both given end actions are smooth for a strict exact sequence with smooth middle term. -/
theorem smooth_ends {d : R.CoverData} {U V W : Action R.G} (t : ShortExact U V W)
    (b : CasselmanWallach d (operators V)) :
    CasselmanWallach d (operators U) ∧ CasselmanWallach d (operators W) :=
  ⟨smooth_embedded b t.i t.inc t.closed,
    smooth_quotient (d := d) (X := V) (Y := W) b ⟨t.q, t.proj, t.onto, t.openMap⟩⟩

/-- Transfer closure using the original two maps, with their topologies unchanged. -/
theorem category_of_real_chart (A : CharacterSpace G) (d : R.CoverData) (i : R.G ≃* G)
    (m : ∀ X : Action G, X ∈ A.cw ↔ CasselmanWallach d (operators (pull i.toMonoidHom X))) :
    FinePure.Category A where
  closed t b := (m _).mpr (smooth_ends (pullExact i.toMonoidHom t) ((m _).mp b)).1
  quotient t b := (m _).mpr (smooth_ends (pullExact i.toMonoidHom t) ((m _).mp b)).2

/-- Compactly supported smooth tests and the full native category.
The length statements work for any choice of trace distributions. -/
def onCover (d : R.CoverData) (τ : Action R.G → (testFunctions R.G →ₗ[ℂ] ℂ)) :
    CharacterSpace R.G :=
  ⟨testFunctions R.G, (smoothCategory d).cw, τ⟩

/-- On the actual cover the chart is the identity, without a rank assumption. -/
theorem onCover_finite (d : R.CoverData) (τ : Action R.G → (testFunctions R.G →ₗ[ℂ] ℂ)) :
    FinePure.Category (onCover d τ) ∧ (onCover d τ).category.FiniteLength :=
  ⟨category_of_real_chart _ d (MulEquiv.refl _) (fun _ ↦ Iff.rfl),
    finite_of_real_chart _ d (MulEquiv.refl _) (fun _ ↦ Iff.rfl)⟩

open Analysis (Kind)
open Orbit GoodCoinvariant GoodParameter GoodIntegral.OscillatorChoice

variable {D : LocalData} {M : Models}

/-- Use the full smooth atlas on the original group of a catalog.
The catalog group need only be an abstract copy of the topological cover. -/
def onCatalog (b : Catalog D M) (s : Kind) (z : Signs)
    (T : Submodule ℂ (M.G s z → ℂ)) (τ : Action (M.G s z) → (T →ₗ[ℂ] ℂ)) :
    CharacterSpace (M.G s z) :=
  ⟨T, ((FullCatalog.full b).atlas s z).cw, τ⟩

/-- The two-way comparison is a theorem at every valid signature of the full catalog. -/
theorem onCatalog_finite (b : Catalog D M) (s : Kind) (z : Signs) (v : Parameter.Valid s z)
    (T : Submodule ℂ (M.G s z → ℂ)) (τ : Action (M.G s z) → (T →ₗ[ℂ] ℂ)) :
    FinePure.Category (onCatalog b s z T τ) ∧ (onCatalog b s z T τ).category.FiniteLength :=
  ⟨category_of_real_chart _ (b s z v).cover (b s z v).chart (FullCatalog.smooth b s z v),
    finite_of_real_chart _ (b s z v).cover (b s z v).chart (FullCatalog.smooth b s z v)⟩

end BMSZ.Theory.CharacterSpace
