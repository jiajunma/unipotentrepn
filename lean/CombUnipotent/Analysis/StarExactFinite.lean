import CombUnipotent.Analysis.StarExactDouble

/-!
# The finite comparisons in Theorem 7.12(a)–(c)

Start with two block decompositions of the same matrix coefficient
before integration. The two finite index sets may have different sizes.
The determinant in (b) passes between the factors of the product.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E F G : Type*} {U V : ι → Type*} {W Z : κ → Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalAddGroup (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, TopologicalSpace (W i)] [∀ i, IsTopologicalAddGroup (W i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]

/-- The two splittings of Lemma 7.9(a)–(c) induce a topological
equivalence on the corresponding direct sums of integral quotients. -/
theorem theorem_7_12_abc [MeasurableSpace G] {dg : Measure G}
    (e : E ≃L[ℂ] (∀ i, U i)) (r : F → (∀ i, V i)) (hr : Function.Surjective r)
    (e' : E ≃L[ℂ] (∀ j, W j)) (r' : F → (∀ j, Z j)) (hr' : Function.Surjective r')
    (A : G → Pairing E F) (B : ∀ i, G → Pairing (U i) (V i))
    (C : ∀ j, G → Pairing (W j) (Z j))
    (hb : ∀ i x y, Integrable (fun g ↦ B i g x y) dg)
    (hc : ∀ j x y, Integrable (fun g ↦ C j g x y) dg)
    (he : ∀ g x y, A g x y = ∑ i, B i g (e x i) (r y i))
    (he' : ∀ g x y, A g x y = ∑ j, C j g (e' x j) (r' y j)) :
    let P := fun i ↦ integratePair (B i) (hb i)
    let Q := fun j ↦ integratePair (C j) (hc j)
    ∃ d : (∀ i, Star (P i)) ≃L[ℂ] (∀ j, Star (Q j)),
      ∀ x j, d (fun i ↦ (P i).ker.mkQ (e x i)) j = (Q j).ker.mkQ (e' x j) := by
  have ha (x : E) (y : F) : Integrable (fun g ↦ A g x y) dg := by
    simp only [he]
    exact integrable_finsetSum _ (fun i _ ↦ hb i _ _)
  obtain ⟨l,hl⟩ := integral_split e r hr A B ha hb he
  obtain ⟨m,hm⟩ := integral_split e' r' hr' A C ha hc he'
  refine ⟨l.symm.trans m,fun x j ↦ ?_⟩
  rw [← show l ((integratePair A ha).ker.mkQ x) =
    (fun i ↦ (integratePair (B i) (hb i)).ker.mkQ (e x i)) from funext (hl x)]
  simp only [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply,hm]

omit [Fintype ι] [Fintype κ] [∀ i, IsTopologicalAddGroup (U i)]
  [∀ i, IsTopologicalAddGroup (W i)] in
/-- If the two coordinate decompositions intertwine an operator, the
map constructed above intertwines its induced operators as well. -/
theorem comparison_equivariant
    (e : E ≃L[ℂ] (∀ i, U i)) (e' : E ≃L[ℂ] (∀ j, W j))
    (P : ∀ i, Pairing (U i) (V i)) (Q : ∀ j, Pairing (W j) (Z j))
    (d : (∀ i, Star (P i)) ≃L[ℂ] (∀ j, Star (Q j)))
    (hd : ∀ x j, d (fun i ↦ (P i).ker.mkQ (e x i)) j = (Q j).ker.mkQ (e' x j))
    (T : E → E) (L : ∀ i, Star (P i) → Star (P i)) (R : ∀ j, Star (Q j) → Star (Q j))
    (hl : ∀ x i, L i ((P i).ker.mkQ (e x i)) = (P i).ker.mkQ (e (T x) i))
    (hr : ∀ x j, R j ((Q j).ker.mkQ (e' x j)) = (Q j).ker.mkQ (e' (T x) j))
    (z : ∀ i, Star (P i)) (j : κ) :
    d (fun i ↦ L i (z i)) j = R j (d z j) := by
  choose y hy using fun i ↦ (P i).ker.mkQ_surjective (z i)
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← show (fun i ↦ (P i).ker.mkQ (e x i)) = z from funext hy]
  simp only [hl,hd,hr]

section Twist
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [TopologicalSpace F]

/-- The input determinant can be placed on either of the two
coefficients in (7.4). This works for arbitrary scalar multipliers. -/
theorem transfer_twist [MeasurableSpace G] {dg : Measure G}
    (A : G → Pairing E F) (B : G → Pairing X Y) (χ : G → ℂ)
    {P P' : Seminorm ℂ (CompletedTensor E X)} {Q Q' : Seminorm ℂ (CompletedTensor F Y)}
    {c c' : ℝ}
    (I : MatrixIntegral dg A (fun g ↦ χ g • B g) P Q c)
    (J : MatrixIntegral dg (fun g ↦ χ g • A g) B P' Q' c') : I.form = J.form := by
  apply tensor_ext I.form J.form I.continuous_form J.continuous_form
  intro x y u v
  simp only [I.formula,J.formula,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  funext g
  ring

omit [TopologicalSpace E] [TopologicalSpace F] in
/-- The remaining output determinant acts on the reduced space. -/
theorem twist_action {A : Pairing E F} {L : E →ₗ[ℂ] E} {R : F →ₗ[ℂ] F}
    (a : Pairing.Adjoint A L R) (z : ℂ) :
    ∃ b : Pairing.Adjoint A (z • L) (z • R), ∀ u, b.action u = z • a.action u := by
  have b : Pairing.Adjoint A (z • L) (z • R) := by
    intro x y
    simp only [LinearMap.smul_apply,map_smul,a x y]
  refine ⟨b,fun u ↦ ?_⟩
  obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective u
  simp only [Pairing.Adjoint.action_mk,LinearMap.smul_apply,map_smul]

end Twist

section Cokernel
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {P : Pairing E F} {Q : Pairing X Y} {i : E →ₗ[ℂ] X}

omit [TopologicalSpace E] in
/-- The induced operator on J and equivariance of the arrow from the
third coinvariant space, checked on original tensor representatives. -/
theorem cokernel_equivariant (d : Carries P Q i)
    {L : E →ₗ[ℂ] E} {R : F →ₗ[ℂ] F} {S : X →ₗ[ℂ] X} {T : Y →ₗ[ℂ] Y}
    (a : Pairing.Adjoint P L R) (b : Pairing.Adjoint Q S T)
    (h : ∀ x, i (L x) = S (i x))
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (p : X → Z) (hp : Function.Surjective p)
    (s : Z → Z) (hs : ∀ x, s (p x) = p (S x))
    (D : Z → d.Cok) (hD : ∀ x, D (p x) = d.raw x) :
    ∃ t : d.Cok →ₗ[ℂ] d.Cok,
      (∀ x, t ((LinearMap.range d.map).mkQ x) = (LinearMap.range d.map).mkQ (b.action x)) ∧
      ∀ z, t (D z) = D (s z) := by
  have hk : LinearMap.range d.map ≤ (LinearMap.range d.map).comap b.action := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.action x,d.equivariant a b h x⟩
  refine ⟨(LinearMap.range d.map).mapQ (LinearMap.range d.map) b.action hk,
    fun _ ↦ rfl,fun z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := hp z
  rw [hs,hD,hD]
  rfl

end Cokernel

end BMSZ.Analysis.StarExact
