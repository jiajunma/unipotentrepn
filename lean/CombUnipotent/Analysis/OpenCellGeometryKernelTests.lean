import CombUnipotent.Analysis.OpenCellGeometryKernelRelations

/-! # Zero-order restrictions suffice for all the compact-open jets -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {X ι : Type*} [TopologicalSpace X]

/-- The test carries no linear extension of a scalar section. -/
structure MatrixTest (M : Model H Y F W χ ρ) (X : Type*) [TopologicalSpace X] (Z : Type) where
  base : X → Y
  ev : ∀ w, Continuous (fun x ↦ M.fib.ev (base x) w)
  p : Seminorm ℂ E
  hp : Continuous p
  L : F →L[ℂ] F
  R : W →L[ℂ] W
  matched : Matched M L R
  z : G → X → Z

namespace MatrixTest

def test (J : MatrixTest M X Z) : Seminorm ℂ W :=
  ⨆ x, J.p.comp ((M.fib.ev (J.base x)).comp J.R).toLinearMap

abbrev Ambient (V Z : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  SchwartzMap ((V →L[ℝ] V) × Z) ℂ

variable (A : G → V →L[ℝ] V) (ev : Y → F →L[ℂ] ℂ) (J : ι → MatrixTest M X Z)

def relation (i : ι) : Submodule ℂ (F × Ambient V Z) where
  carrier := {w | ∀ g x,
    ev (M.a g ((J i).base x)) ((J i).L w.1) = w.2 (A g,(J i).z g x)}
  zero_mem' := by simp
  add_mem' hu hv g x := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,hu g x,hv g x]
    rfl
  smul_mem' c u hu g x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hu g x]
    rfl

theorem closed (i : ι) : IsClosed (relation A ev J i : Set (F × Ambient V Z)) := by
  let D := fun g x ↦ {w : F × Ambient V Z |
    ev (M.a g ((J i).base x)) ((J i).L w.1) = w.2 (A g,(J i).z g x)}
  have e : (relation A ev J i : Set (F × Ambient V Z)) = ⋂ g, ⋂ x, D g x := by
    ext w
    simp [D,relation]
  rw [e]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun x ↦ isClosed_eq
    ((ev _).continuous.comp ((J i).L.continuous.comp continuous_fst))
    ((Kernel.point (A g,(J i).z g x)).continuous.comp continuous_snd)

variable (hv : ∀ y f, ev y f = M.value f y)

def jetChart (hv : ∀ y f, ev y f = M.value f y) (i : ι) :
    JetChart M A (family.project (relation A ev J)) X Z where
  base := (J i).base
  ev := (J i).ev
  p := (J i).p
  hp := (J i).hp
  L := (J i).L
  R := (J i).R
  matched := (J i).matched
  z := (J i).z
  D := family.entry _ i
  chart g x f := by rw [← hv]; exact f.property i g x

/-- For a fixed compact parametrization each scalar restriction extends as
some Schwartz function. No linearity, continuity or uniqueness of the choice
of extension is assumed. -/
def Restricts : Prop :=
  ∀ i f, ∃ u : Ambient V Z, ∀ g x,
    M.value f (M.a g ((J i).base x)) = u (A g,(J i).z g x)

variable [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F] [CompleteSpace F]
  [CompactSpace X] [IsTopologicalAddGroup E] [MeasurableSpace G] {μ : Measure G}
  {n : ℕ} {D : Coord n → ℝ} {a b ν : ℝ} {T : Cartan μ D}

include ev hv in
theorem rapid (he : Expands T A) (hm : Measurable (height A))
    (hd : Density a b ν D) (hb : 0 ≤ b) (hρ : Moderate A ρ) (hχ : ∀ g, ‖χ g‖ = 1)
    (hr : Restricts A J) (ht : WithSeminorms (fun i ↦ (J i).test)) :
    Nonempty (Rapid μ M.δ M.elementary) := by
  have hs (i f) : ∃ u, (f,u) ∈ relation A ev J i := by
    obtain ⟨u,hu⟩ := hr i ((J i).L f)
    exact ⟨u,fun g x ↦ (hv _ _).trans (hu g x)⟩
  let R := relation A ev J
  have hsur : Function.Surjective (family.project R) := family.onto R hs
  have hopen : IsOpenMap (family.project R) :=
    family.open_of_closed R hs (closed A ev J)
  have htop : WithSeminorms (fun i ↦ (jetChart A ev J hv i).test) := ht
  exact rapid_of_geometry (P := family R) (q := family.project R) (M := M)
    he hm hd hb hρ hχ hsur hopen (jetChart A ev J hv) htop

end MatrixTest
end BMSZ.Analysis.OpenCell.Induction
