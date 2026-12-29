import CombUnipotent.Annihilator.Coherent
import CombUnipotent.Annihilator.Tensor

/-!
# Complex Grothendieck groups with their infinitesimal-character blocks

An enumeration of the simple isomorphism classes gives the finite-support
model. Tensor operators are defined on those classes by the actual lists of
composition factors. This works for an infinite global set of simple labels.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module RealTorus.Coherent BMSZ.Theory
open Wall (Fibre Series)
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I J : Type}

/-- The complexification of a finite-length Grothendieck group, in its
simple basis. A finite-length presentation is still required for applications. -/
abbrev KGroup (I : Type) := I →₀ ℂ

def irrBasis (I : Type) : Basis I ℂ (KGroup I) := Finsupp.basisSingleOne

def classOf (l : List I) : KGroup I := (l.map (irrBasis I)).sum

theorem classOf_mem (U : Submodule ℂ (KGroup I)) (l : List I)
    (h : ∀ j ∈ l, irrBasis I j ∈ U) : classOf l ∈ U := by
  induction l with
  | nil => exact U.zero_mem
  | cons i l ih =>
    simp only [classOf,List.map_cons,List.sum_cons]
    exact U.add_mem (h _ List.mem_cons_self) (ih fun j hj ↦ h _ (List.mem_cons_of_mem _ hj))

/-- Labels for the simple objects of Rep(𝔤,𝔟), up to isomorphism. -/
structure HighestLabels (B : Flag D) (I : Type) where
  obj : I → Fibre D.U
  belongs (i) : B.Rep (obj i)
  simple (i) : (obj i).Simple
  exhaustive (M : Fibre D.U) : B.Rep M → M.Simple → ∃ i, Equivalent M (obj i)
  distinct (i j) : Equivalent (obj i) (obj j) → i = j

/-- The pair and the chosen complex homomorphism are part of the real
input. The action of the compact group is retained in the equality test. -/
structure RealLabels {A : SmoothGroup} {F : RealFormData A D}
    (S : RealSetting F) (I : Type) where
  obj : I → HCModule S
  simple (i) : (obj i).Simple
  exhaustive (M : HCModule S) : M.Simple → ∃ i, M.Equivalent (obj i)
  distinct (i j) : (obj i).Equivalent (obj j) → i = j

/-- A family of representatives for the finite-dimensional tensor factors.
The analytic group in §4 enters through Q. -/
structure Tensors (Q : R.Lattice) where
  F : Type
  obj : F → Fibre D.U
  weights : F → Multiset Q.Q
  valid (f) : Flag.Roots.WeightsOf (B := B) Q.Q (obj f) (weights f)
  complete (M : Fibre D.U) (s : Multiset Q.Q) :
    Flag.Roots.WeightsOf (B := B) Q.Q M s → ∃ f, Equivalent M (obj f) ∧ weights f = s

namespace Tensors
variable (T : Tensors Q)

/-- The character algebra model of R(𝔤,Q). Multiplication adds weights. -/
def character (f : T.F) : AddMonoidAlgebra ℂ Q.Q :=
  ((T.weights f).map (fun β ↦ AddMonoidAlgebra.single β (1 : ℂ))).sum

def ring : Subalgebra ℂ (AddMonoidAlgebra ℂ Q.Q) :=
  Algebra.adjoin ℂ (Set.range T.character)

def element (f : T.F) : T.ring := ⟨T.character f,Algebra.subset_adjoin (Set.mem_range_self f)⟩


/-- An arbitrary module for the character algebra, with a block at every
point of the lattice coset. This permits targets other than Grothendieck spaces. -/
structure Action (T : Tensors Q) (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : T.ring →ₐ[ℂ] Module.End ℂ V
  block : Q.Q → Submodule ℂ V

variable {T} {V : Type} [AddCommGroup V] [Module ℂ V]

def Action.system (K : T.Action V) : System Q.Q V where
  block := K.block
  F := T.F
  weights := T.weights
  tensor f := K.act (T.element f)

/-- A target with exactly the two properties of Counting 3.1. -/
abbrev Action.Family (K : T.Action V) (lam : B.Weight) :=
  LambdaFamily K.system (Q.action lam)

abbrev Action.Coherent (K : T.Action V) := Coh K.system

end Tensors

/-- Tensor factors with one and the same tensor matrix for every simple
input. The coefficients must be those of the indicated finite module. -/
structure Products (T : Tensors Q) (M : I → Fibre D.U) where
  obj : T.F → I → Fibre D.U
  n : T.F → ℕ
  basis (f) : Basis (Fin (n f)) ℂ (T.obj f).V
  action (f) : D.U →ₐ[ℂ] Matrix (Fin (n f)) (Fin (n f)) D.U
  degree (f X i j) : action f (D.gen X) i j =
    (if i = j then D.gen X else 0) +
      algebraMap ℂ D.U ((basis f).coord i ((T.obj f).d (D.gen X) (basis f j)))
  identify (f i) : Fibre.Tensor (action f) (M i) (obj f i)
  factors : T.F → I → List I
  series (f i) : Series (obj f i) M ⊤ (factors f i)

namespace Products
variable {T : Tensors Q} {M : I → Fibre D.U} (P : Products T M)

def tensor (f : T.F) : KGroup I →ₗ[ℂ] KGroup I :=
  (irrBasis I).constr ℂ fun i ↦ classOf (P.factors f i)

theorem tensor_irr (f : T.F) (i : I) :
    P.tensor f (irrBasis I i) = classOf (P.factors f i) := by simp [tensor]

/-- Well-defined action of the complex tensor character algebra. -/
def ModuleLaw : Prop :=
  ∃ a : T.ring →ₐ[ℂ] Module.End ℂ (KGroup I), ∀ f, a (T.element f) = P.tensor f

variable (χ : B.Weight → TypeAPacket.Character D.U) (lam : B.Weight)

/-- Grothendieck space of the specified generalized central character. -/
def block (M : I → Fibre D.U) (χ : TypeAPacket.Character D.U) :=
  Wall.basal (irrBasis I) {i | Generalized χ (M i)}

def system : System Q.Q (KGroup I) where
  block q := block M (χ (lam + q.val))
  F := T.F
  weights := T.weights
  tensor := P.tensor

/-- Each composition factor is in a predicted block, as in Definition 3.1. -/
def TensorCharacters : Prop :=
  ∀ f q i, Generalized (χ (lam + (q : Q.Q).val)) (M i) →
    ∀ j ∈ P.factors f i, ∃ β ∈ T.weights f, Generalized (χ (lam + (q + β).val)) (M j)

theorem tensor_blocks (h : P.TensorCharacters χ lam) (f : T.F) (q : Q.Q) :
    ((P.system χ lam).block q).map (P.tensor f) ≤
      ⨆ β ∈ T.weights f, (P.system χ lam).block (q + β) := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change P.tensor f (irrBasis I i) ∈ ⨆ β ∈ T.weights f, (P.system χ lam).block (q + β)
  rw [P.tensor_irr]
  apply classOf_mem
  intro j hj
  obtain ⟨β,hβ,he⟩ := h f q i hi j hj
  exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ
    (Wall.basic _ he))

theorem family (h : P.TensorCharacters χ lam)
    (w : (P.system χ lam).Invariant (Q.action lam)) :
    LambdaFamily (P.system χ lam) (Q.action lam) :=
  ⟨w.block,P.tensor_blocks χ lam h⟩

end Products


section Real
variable {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}

/-- An actual filtration by simple pairs. A differentiated series alone cannot
distinguish two different actions of the component group. -/
inductive PairSeries (X : HCModule S) (Y : I → HCModule S) :
    Submodule ℂ X.M.V → List I → Prop
  | nil : PairSeries X Y ⊥ []
  | add {U V : Submodule ℂ X.M.V} {L : List I} {i : I}
      (prev : PairSeries X Y U L) (le : U ≤ V)
      (layer : Wall.Factor X.M (Y i).M U V)
      (stable : ∀ k (x : V), X.action k x ∈ V)
      (equiv : ∀ k (x : V), layer.q ⟨X.action k x,stable k x⟩ = (Y i).action k (layer.q x)) :
      PairSeries X Y V (L ++ [i])

theorem PairSeries.forget {X : HCModule S} {Y : I → HCModule S}
    {V : Submodule ℂ X.M.V} {L : List I} (s : PairSeries X Y V L) :
    Series X.M (fun i ↦ (Y i).M) V L := by
  induction s with
  | nil => exact .nil
  | add _ le f _ _ ih => exact .add ih le f

/-- Identify the action on the finite tensor factor, including the pullback
of the holomorphic representation to the full compact group. -/
structure Integrated (S : RealSetting F) (M : Fibre D.U) where
  rep : Representation ℂ S.C.G M.V
  d : S.complex.L →ₗ[ℂ] Module.End ℂ M.V
  differential (X v l) : S.C.Differential X (fun g ↦ (l : Dual ℂ M.V) (rep g v))
    (l (d (S.identify.map X) v))
  restrict (X) : d (S.identify.map (S.ι.diff X)) = M.d (D.gen (F.j.map X))

/-- Finite characters suffice for the real action. To handle a Lie module
with central Jordan blocks it suffices to integrate a representative having
the same character. -/
structure RealProducts (T : Tensors Q) (Y : RealLabels S I) where
  analytic : Analytic S Q
  character (f : T.F) : ∃ g, T.weights f = T.weights g ∧ Nonempty (Integrated S (T.obj g))
  product : Products T (fun i ↦ (Y.obj i).M)
  law : product.ModuleLaw
  pairs (g : T.F) (δ : Integrated S (T.obj g)) (i : I) :
    ∃ X : HCModule S, PairSeries X Y.obj ⊤ (product.factors g i) ∧
      ∃ e : Wall.Fibre.Tensor (product.action g) (Y.obj i).M X.M,
      ∀ k v j, e.e (X.action k v) j = ∑ l,
        ((product.basis g).coord j (δ.rep (S.ι.hom (S.includeK.hom k)) (product.basis g l))) •
          (Y.obj i).action k (e.e v l)

theorem integrated_iff (S : RealSetting F) (M : Fibre D.U) :
    Nonempty (Integrated S M) ↔ Integrates S M := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.rep,t.d,t.differential,t.restrict⟩
  · rintro ⟨h,d,e,r⟩
    exact ⟨⟨h,d,e,r⟩⟩

end Real

end BMSZ.Counting.Continuation.AV
