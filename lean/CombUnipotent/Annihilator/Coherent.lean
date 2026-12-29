import CombUnipotent.Annihilator.HighestWeight
import CombUnipotent.Annihilator.OrbitShift
import Mathlib.LinearAlgebra.Reflection

/-!
# Lattices, coherent families and the two continuation groups

The coordinates of λ+Q are elements of Q. The full group W acts on tensor
weights. Its subgroup W_Λ stabilizes the coset. The reflections in the integral
roots generate W(Λ), which acts on each root-lattice subcoset.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall (Fibre)
open Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

/-- The coroot formula in the actual weight space. -/
def reflect (α : R.positive) : B.Weight ≃ₗ[ℂ] B.Weight :=
  Module.reflection (x := α.val) (f := Dual.eval ℂ B.h (R.coroot α.val)) (R.pair _ α.prop)

theorem reflect_apply (α : R.positive) (ν : B.Weight) :
    R.reflect α ν = ν - ν (R.coroot α.val) • α.val := rfl

def weyl : Subgroup (B.Weight ≃ₗ[ℂ] B.Weight) :=
  Subgroup.closure (Set.range R.reflect)

def reflection (α : R.positive) : R.weyl :=
  ⟨R.reflect α,Subgroup.subset_closure (Set.mem_range_self _)⟩

def integralGroup (lam : B.Weight) : Subgroup R.weyl :=
  Subgroup.closure (R.reflection '' {α | R.integral lam α.val})

def simpleIntegral (lam : B.Weight) (α : R.positive) : Prop :=
  R.integral lam α.val ∧ ¬ ∃ β γ : R.positive,
    R.integral lam β.val ∧ R.integral lam γ.val ∧ α.val = β.val + γ.val

/-- The intermediate lattice in Counting §3.1. -/
structure Lattice (R : B.Roots) where
  Q : AddSubgroup B.Weight
  roots : R.rootLattice ≤ Q
  integral : (Q : Set B.Weight) ⊆ R.weightGroup
  stable (w : R.weyl) (β : B.Weight) : β ∈ Q → w.val β ∈ Q

namespace Lattice
variable {R} (A : R.Lattice) (lam : B.Weight)

def coset : Set B.Weight := Set.range fun q : A.Q ↦ lam + q.val

/-- The stabilizer W_Λ can be larger than the integral reflection group. -/
def stabilizer : Subgroup R.weyl where
  carrier := {w | w.val lam - lam ∈ A.Q}
  one_mem' := by change lam - lam ∈ A.Q; simp
  mul_mem' := by
    intro g h hg hh
    change g.val (h.val lam) - lam ∈ A.Q
    have hm := A.Q.add_mem (A.stable g _ hh) hg
    rwa [map_sub,sub_add_sub_cancel] at hm
  inv_mem' := by
    intro g hg
    have hm := A.Q.neg_mem (A.stable g⁻¹ _ hg)
    change -(g.val.symm (g.val lam - lam)) ∈ A.Q at hm
    rw [map_sub,LinearEquiv.symm_apply_apply,neg_sub] at hm
    exact hm

theorem integral_le : R.integralGroup lam ≤ A.stabilizer lam := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨α,hα,rfl⟩
  obtain ⟨n,hn⟩ := hα
  change R.reflect α lam - lam ∈ A.Q
  rw [R.reflect_apply,hn,sub_right_comm,sub_self,zero_sub,Int.cast_smul_eq_zsmul]
  exact A.Q.neg_mem (A.Q.zsmul_mem (A.roots (AddSubgroup.subset_closure α.prop)) _)

def linear (w : R.weyl) : A.Q →+ A.Q where
  toFun q := ⟨w.val q.val,A.stable w _ q.prop⟩
  map_add' _ _ := Subtype.ext (map_add w.val _ _)
  map_zero' := Subtype.ext (map_zero w.val)

def move (w : A.stabilizer lam) (q : A.Q) : A.Q :=
  ⟨w.val.val (lam + q.val) - lam,by
    rw [map_add,add_sub_right_comm]
    exact A.Q.add_mem w.prop (A.stable _ _ q.prop)⟩

def action : Coset (A.stabilizer lam) A.Q where
  act := A.move lam
  linear w := A.linear w.val
  one q := Subtype.ext (show lam + q.val - lam = q.val by abel)
  mul g h q := Subtype.ext (by
    change g.val.val (h.val.val (lam + q.val)) - lam =
      g.val.val (lam + (h.val.val (lam + q.val) - lam)) - lam
    rw [add_sub_cancel])
  translate g p q := Subtype.ext (by
    change g.val.val (lam + (p.val + q.val)) - lam =
      g.val.val (lam + p.val) - lam + g.val.val q.val
    rw [← add_assoc,map_add,add_sub_right_comm])

def weights : Weights (A.action lam) R.weyl where
  incl := (A.stabilizer lam).subtype
  lin := A.linear
  one _ := rfl
  mul _ _ _ := rfl
  agree _ _ := rfl

/-- Restriction from W_Λ to W(Λ) on coherent families. -/
def integralIn := Subgroup.inclusion (A.integral_le lam)

/-- W_ν inside the integral group, for ν = λ + q. -/
def wall (q : A.Q) : Subgroup (R.integralGroup lam) where
  carrier := {g | g.val.val (lam + q.val) = lam + q.val}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.val.val (h.val.val _) = _
    exact (congrArg g.val.val hh).trans hg
  inv_mem' := by
    intro g hg
    exact g.val.val.symm_apply_eq.mpr (Eq.symm hg)

end Lattice
end Flag.Roots

variable {L V W : Type} [AddCommGroup L] [AddCommGroup V] [Module ℂ V] [Group W]

/-- Counting 3.1. Tensor weights can occur repeatedly. The block sum is
a sum of subspaces, so repetitions do not affect this inclusion. -/
structure LambdaFamily (P : System L V) (A : Coset W L) : Prop where
  invariant (g : W) (ν : L) : P.block (A.act g ν) = P.block ν
  tensor (F : P.F) (ν : L) :
    (P.block ν).map (P.tensor F) ≤ ⨆ β ∈ P.weights F, P.block (ν + β)

/-- Counting 3.2. Unlike the preceding subspace sum, this sum counts
each weight with its multiplicity. -/
def IsCoherent (P : System L V) (Ψ : L → V) : Prop :=
  (∀ ν, Ψ ν ∈ P.block ν) ∧ ∀ F ν,
    P.tensor F (Ψ ν) = ((P.weights F).map fun β ↦ Ψ (ν + β)).sum

theorem coherent_iff (P : System L V) (Ψ : L → V) : Ψ ∈ P.space ↔ IsCoherent P Ψ := Iff.rfl

abbrev Coh (P : System L V) := P.space

/-- Weyl invariance of characters is separate from the two axioms in 3.1. -/
def Symmetric (P : System L V) (A : Coset W L) : Prop :=
  ∀ g f, (P.weights f).map (A.linear g) = P.weights f

variable {P : System L V} {A : Coset W L}

def continuation (E : LambdaFamily P A) (h : Symmetric P A) :
    Representation ℂ W (Coh P) := System.continuation ⟨E.invariant,h⟩

theorem eq_3_1 (E : LambdaFamily P A) (h : Symmetric P A)
    (w : W) (Ψ : Coh P) (ν : L) :
    (continuation E h w Ψ).val ν = Ψ.val (A.act w⁻¹ ν) := rfl

/-- A block-preserving linear map intertwining the tensor operators. The two
systems may index the same finite-dimensional representations differently. -/
structure Morphism {V' : Type} [AddCommGroup V'] [Module ℂ V']
    (P : System L V) (P' : System L V') where
  η : V →ₗ[ℂ] V'
  block (ν) : Set.MapsTo η (P.block ν) (P'.block ν)
  intertwine (F : P'.F) : ∃ f, P.weights f = P'.weights F ∧
    ∀ v, η (P.tensor f v) = P'.tensor F (η v)

namespace Morphism
variable {V' : Type} [AddCommGroup V'] [Module ℂ V']
  {P' : System L V'} (m : Morphism P P')

def push : Coh P →ₗ[ℂ] Coh P' where
  toFun Ψ := ⟨m.η ∘ Ψ.val,fun ν ↦ m.block ν (Ψ.property.1 ν),by
    intro f ν
    obtain ⟨F,e,a⟩ := m.intertwine f
    simp only [Function.comp_apply,← a,Ψ.property.2 F ν,e,map_multiset_sum,
      Multiset.map_map]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add m.η _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul m.η _ _)

theorem eq_3_2 (E : LambdaFamily P A) (h : Symmetric P A)
    (E' : LambdaFamily P' A) (h' : Symmetric P' A) (w : W) (Ψ : Coh P) :
    m.push (continuation E h w Ψ) = continuation E' h' w (m.push Ψ) := rfl

end Morphism

/-- Integration to G_ℂ, with complex-linear differential, via the particular
homomorphism fixed in §4. This accounts for a possible kernel of dι. -/
def Integrates {A : SmoothGroup} {F : RealFormData A D} (S : RealSetting F)
    (M : Fibre D.U) : Prop :=
  ∃ (δ : Representation ℂ S.C.G M.V) (d : S.complex.L →ₗ[ℂ] Module.End ℂ M.V),
    (∀ X v l, S.C.Differential X (fun g ↦ (l : Dual ℂ M.V) (δ g v))
      (l (d (S.identify.map X) v))) ∧
    ∀ X, d (S.identify.map (S.ι.diff X)) = M.d (D.gen (F.j.map X))

/-- The analytic lattice Q_ι is specified by the weights of finite-dimensional
holomorphic representations. All weights here are counted after pullback. -/
def Analytic {A : SmoothGroup} {F : RealFormData A D} (S : RealSetting F)
    {R : B.Roots} (Q : R.Lattice) : Prop :=
  ∀ ν : B.Weight, ν ∈ Q.Q ↔ ∃ (M : Fibre D.U) (s : Multiset (⊤ : AddSubgroup B.Weight)),
    Integrates S M ∧ Flag.Roots.WeightsOf (B := B) ⊤ M s ∧ ⟨ν,by trivial⟩ ∈ s

end BMSZ.Counting.Continuation.AV
