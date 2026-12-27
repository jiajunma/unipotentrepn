import CombUnipotent.Analysis.IntegralFockWeyl

/-! # Algebraic oscillator data needed by Lemma 8.4 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)]
  {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}
  {K L H D : Type*} [Group K] [Group H] [Fintype D]
  [TopologicalSpace X] {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
  {a : K → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) L a}
  {J : Type*} [Fintype ι] {D₀ : Joint F ι J K}

def coeffOp (h : MomentAction V ι) (s : Pol ι →ₗ[Poly V] Pol ι) :
    Module.End ℂ (Pol ι) where
  toFun := s
  map_add' := map_add s
  map_smul' c p := by
    change s (c • p) = c • s p
    rw [← h.scalar_smul,← h.scalar_smul,map_smul]

def creation (u : Coordinate V) : Pol ι :=
  algebraMap (Poly V) (Pol ι) (MvPolynomial.X u)

/-- Data on the polynomial representation before formation of the quotient.
The set J may include all compact infinitesimal directions as well. -/
structure Representation (hF : Layers.Good P i r F)
    (D₀ : Joint F ι J K) (b : TargetMove (Poly V) (Poly W) L a) where
  key : Coordinate V → J
  source : ∀ u (x : alg F), (D₀.source (key u) x).val = F.act u x.val
  srcTail : Coordinate V → Tail ι
  tgtTail : Coordinate W → Tail ι
  srcWeyl : ∀ u, D₀.oscillator (key u) = (srcTail u).op (-creation u)
  tgtCentral : ∀ v, D₀.Central ((tgtTail v).op (creation v))
  move : ∀ k (x : alg F), (D₀.move k x).val = r (i k) x.val
  compact : ∀ k p, D₀.compact k p = a k p
  srcDegree : ∀ k, Degree (a k)
  tgtDegree : ∀ l, Degree (b.move l)
  tgtLie : ∀ l j p, b.move l (D₀.oscillator j p) = D₀.oscillator j (b.move l p)

namespace Representation
variable {hF : Layers.Good P i r F} (R : Representation hF D₀ b)
  (h : MomentAction V ι) (h' : MomentAction W ι)

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
include R in
theorem source_symbol : Source F D₀.value := by
  intro u d p m x
  have ht := D₀.lie (R.key u) p.val (algebraic x)
  rw [R.source,R.srcWeyl,Tail.op_apply,neg_mul,map_add,map_neg,LinearMap.add_apply,
    LinearMap.neg_apply] at ht
  have he : D₀.value (MvPolynomial.X (R := ℂ) u • p.val) x.val -
      D₀.value p.val (F.act u x.val) = D₀.value ((R.srcTail u).apply p.val) x.val := by
    rw [Algebra.smul_def]
    exact sub_eq_iff_eq_add.mpr (neg_add_eq_zero.mp (by
      rw [← add_assoc]; exact ht))
  rw [he]
  apply mem F D₀.value _ x
  have := (R.srcTail u).degree d p
  omega

def raising (R : Representation hF D₀ b) (h' : MomentAction W ι) :
    Raising F D₀.value W where
  moment := h'
  act u := (R.tgtCentral u).induced
  top u d p m x := by
    rw [Joint.Central.apply,Tail.op_apply,map_add,LinearMap.add_apply,Algebra.smul_def]
    change D₀.value (creation u * p.val) x.val + _ -
      D₀.value (creation u * p.val) x.val ∈ _
    rw [add_sub_cancel_left]
    apply mem F D₀.value _ x
    have := (R.tgtTail u).degree d p
    omega

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
include R in
theorem central (l : L) : D₀.Central (coeffOp h (b.move l)) := by
  refine ⟨R.tgtLie l,?_⟩
  intro k p
  change b.move l (D₀.compact k p) = D₀.compact k (b.move l p)
  rw [R.compact,R.compact,b.commute]

def compactData (R : Representation hF D₀ b) (h : MomentAction V ι) : Compact hF b D₀.value where
  t l := (R.central h l).induced
  homogeneous := R.srcDegree
  zero k := by rw [← R.compact,map_zero]
  add k p w := by rw [← R.compact,map_add,R.compact,R.compact]
  diagonal k p m x := by
    have he := D₀.invariant k p (algebraic x)
    rw [R.compact,R.move] at he
    exact he
  graded := R.tgtDegree
  equiv l p x := (R.central h l).apply p x

end Representation
end BMSZ.Analysis.SectionTen.Moment.Fock
