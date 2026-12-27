import CombUnipotent.Analysis.CartanJacobianSectionChamber

/-!
# Angular coordinates on one regular orbit

For a native matrix model, a closed angular parametrization of one
regular compact double orbit works simultaneously on every orbit. The
Cartan decomposition and angular section remain geometric inputs.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} (H : Seed C R)
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

/-- Algebraic KAK decomposability in the fixed axes. -/
def Decomposes : Prop :=
  ∀ g : G, ∃ (l r : M.compact) (v : Coord R.rank), v ∈ ordered R ∧
    (l : G) * H.radial M v * r = g

/-- Angular coverage and uniqueness are only tested at the seed. -/
structure Angular (X : Type*) [TopologicalSpace X] where
  U : Set X
  op : IsOpen U
  ne : U.Nonempty
  compact : IsCompact (closure U)
  left : X → M.compact
  right : X → M.compact
  leftCont : ContinuousOn (fun x ↦ (left x : G)) (closure U)
  rightCont : ContinuousOn (fun x ↦ (right x : G)) (closure U)
  cover : ∀ l r : M.compact, ∃ x ∈ closure U,
    (left x : G) * H.radial M H.t * right x = (l:G) * H.radial M H.t * r
  unique : ∀ x ∈ U, ∀ y ∈ closure U,
    (left x : G) * H.radial M H.t * right x =
    (left y : G) * H.radial M H.t * right y → x = y

namespace Angular
variable {H M} {X : Type*} [TopologicalSpace X] (A : H.Angular M X)

def param (x : X × Coord R.rank) := (A.left x.1 : G) * H.radial M x.2 * A.right x.1

def domain := A.U ×ˢ (ordered R \ walls R)

theorem coord (hf : R.Fits C) {x : X × Coord R.rank} (hx : x.2 ∈ ordered R) :
    M.coord R hf (A.param x) = x.2 := by
  rw [param,M.coord_compact,H.coord M hf hx.1 hx.2]

omit [FiniteDimensional ℂ V] in
theorem onto (h : H.Decomposes M) (g : G) :
    ∃ x ∈ closure A.U ×ˢ ordered R, A.param x = g := by
  obtain ⟨l,r,v,hv,rfl⟩ := h g
  obtain ⟨x,hx,he⟩ := A.cover l r
  exact ⟨(x,v),⟨hx,hv⟩,H.same_orbit M H.t H.regular he v⟩

theorem separated (hf : R.Fits C) (x) (hx : x ∈ A.domain)
    (y) (hy : y ∈ closure A.U ×ˢ ordered R) (he : A.param x = A.param y) : x = y := by
  have hv : x.2 = y.2 := by rw [← A.coord hf hx.2.1,he,A.coord hf hy.2]
  refine Prod.ext (A.unique _ hx.1 _ hy.1 ?_) hv
  unfold param at he
  rw [← hv] at he
  exact H.same_orbit M x.2 hx.2.2 he H.t

variable [IsTopologicalGroup G]

def parameters (hf : R.Fits C) (hn : M.Native) (h : H.Decomposes M) :
    ClosedParameters (M.coord R hf) X where
  F := A.param
  K := closure A.U
  compact := A.compact
  region := ordered R
  closed := ordered_closed R
  D := A.domain
  openSet := A.op.prod (regular_open R)
  subset := fun _ hx ↦ ⟨subset_closure hx.1,hx.2.1⟩
  continuous := hn.continuous_coord _ _
  forward := ((A.leftCont.comp (s := closure A.U ×ˢ ordered R) continuous_fst.continuousOn (fun _ hx ↦ hx.1)).mul
    ((H.continuous M hn).comp continuous_snd).continuousOn).mul
      (A.rightCont.comp (s := closure A.U ×ˢ ordered R) continuous_fst.continuousOn (fun _ hx ↦ hx.1))
  coord := fun _ hx ↦ A.coord hf hx.2
  cover := A.onto h
  unique := A.separated hf

end Angular
end BMSZ.Analysis.Polar.Seed
