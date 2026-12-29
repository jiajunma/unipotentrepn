import CombUnipotent.Annihilator.Shifts
import CombUnipotent.Annihilator.OrbitShift
import CombUnipotent.Annihilator.TensorProof

/-!
# A geometric cutoff on all values of a coherent family

For any pair of points take a common auxiliary translate. Orbit sums and
central projection transport a tensor-stable subspace in two steps. The
criterion uses one regular evaluation, with no dominance assumption on
the other points. Use the actual lattice stabilizer for the whole coset.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall RealTorus.Coherent Module
open scoped Classical

variable {R G H I J L V 𝔤 : Type} [Ring R] [Algebra ℂ R]
  [Group G] [AddCommGroup L] [Group H] [Fintype H]
  [AddCommGroup 𝔤] [Module ℂ 𝔤] [AddCommGroup V] [Module ℂ V]
  {A : Coset G L} {ρ : Representation ℂ G V} {P : Chart A ρ}

/-- The global simple basis and the action of genuine tensors on its members.
The components can include arbitrary infinitesimal characters. -/
structure Coefficients (D : PBW 𝔤 R) (P : Chart A ρ) (J : Type) where
  irr : Basis J ℂ P.U
  moduleAt : J → Fibre R
  product : P.equations.F → J → Fibre R
  tensor (F j) : FiniteTensor D (moduleAt j) (product F j)
  factors : P.equations.F → J → List J
  series (F j) : Series (product F j) moduleAt ⊤ (factors F j)
  formula (F j) : P.equations.tensor F (irr j) = ((factors F j).map irr).sum

namespace Coefficients
variable {D : PBW 𝔤 R} (M : Coefficients D P J) (S : Set (Dual ℂ 𝔤))

def selected : Set J := {j | D.av (M.moduleAt j) ⊆ S}

/-- K_S of Counting 3.27 and §5, as the span of the retained simple classes. -/
def space := basal M.irr (M.selected S)

/-- Coh_Λ(K_S) as a subspace of the full coherent continuation representation. -/
def cutoff := families P (M.space S)

theorem stable (g : G) : ∀ x ∈ M.cutoff S, ρ g x ∈ M.cutoff S :=
  families_stable _ g

theorem tensor_stable (F : P.equations.F) :
    ∀ z ∈ M.space S, P.equations.tensor F z ∈ M.space S := by
  apply basis_stable
  intro i hi j hj
  rw [M.formula,counted,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,List.count_pos_iff] at hj
  exact (D.antitone ((M.series F i).lower j hj)).trans ((D.tensorBound (M.tensor F i)).trans hi)

variable {B : Weights A H} (T : Shifts P B)

/-- Central projection is diagonal in the simple basis. -/
def Diagonal : Prop :=
  ∀ ν j, (T.projection ν).pr (M.irr j) = 0 ∨ (T.projection ν).pr (M.irr j) = M.irr j

theorem projection_stable (h : M.Diagonal T) (ν : L) :
    ∀ z ∈ M.space S, (T.projection ν).pr z ∈ M.space S := by
  apply basis_stable
  intro i hi j hj
  rcases h ν i with hz|he
  · simp [hz] at hj
  · rw [he] at hj
    exact (in_basal _ _ _).mp (basic M.irr hi) _ hj

/-- An evaluation identifying the basal basis with distinct simple classes
at one regular weight. No indexing of the other simple classes is needed. -/
structure Regular (M : Coefficients D P J) (b : Basis I ℂ V) (μ : L)
    (X : I → Fibre R) where
  regular : Function.Injective fun u ↦ A.act u μ
  label : I ↪ J
  hit (i) : P.value μ (b i) = M.irr (label i)
  agrees (i) : (M.moduleAt (label i)).ann = (X i).ann

namespace Regular
variable {M} {b : Basis I ℂ V} {μ : L} {X : I → Fibre R} (E : M.Regular b μ X)

theorem read (i : I) : (M.irr.coord (E.label i)).comp (P.value μ) = b.coord i := by
  apply b.ext
  intro j
  simp [E.hit,Basis.coord_apply,Finsupp.single_apply]

include E

theorem at_point (x : V) :
    P.value μ x ∈ M.space S ↔ x ∈ basal b {i | D.av (X i) ⊆ S} := by
  constructor
  · intro h
    refine (in_basal _ _ _).mpr fun i hi ↦ ?_
    have hm : M.irr.repr (P.value μ x) (E.label i) ≠ 0 := by
      change (M.irr.coord (E.label i)).comp (P.value μ) x ≠ 0
      rw [E.read]
      exact hi
    have h' : D.av (M.moduleAt (E.label i)) ⊆ S := (in_basal _ _ _).mp h _ hm
    rwa [PBW.av,E.agrees] at h'
  · intro h
    change x ∈ Submodule.span ℂ (b '' {i | D.av (X i) ⊆ S}) at h
    induction h using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      rw [E.hit]
      apply basic
      change D.variety (M.moduleAt (E.label i)).ann ⊆ S
      rw [E.agrees]
      exact hi
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem criterion [Finite G] (hd : M.Diagonal T) :
    M.cutoff S = basal b {i | D.av (X i) ⊆ S} := by
  ext x
  exact (T.all_iff (M.space S) (M.tensor_stable S) (M.projection_stable S T hd)
    E.regular x).trans (E.at_point S x)

theorem basis_iff [Finite G] (hd : M.Diagonal T) (i : I) :
    b i ∈ M.cutoff S ↔ D.av (X i) ⊆ S := by
  rw [E.criterion S T hd]
  exact ⟨fun hi ↦ (in_basal b _ _).mp hi i (by simp), fun hi ↦ basic b hi⟩

end Regular
end Coefficients

end BMSZ.Counting.Continuation.AV
