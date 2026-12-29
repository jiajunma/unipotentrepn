import CombUnipotent.Howe.CenterProjection

/-!
# Harish-Chandra coordinates and normalized matrix coefficients

The chosen forward functional varies polynomially along polynomial
curves by precomposition with the principal antiautomorphism. Its values
on the center are determined by three triangular identities and the
normalization at the unit.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} {v : Realization S D}
  {Z : Type} {C : Center S.sig Z B}

theorem forward_mem {n : ℕ} {T : Triangle v.tangent n} {u : ℂ → List ℂ}
    (hu : ∀ i : Fin n, (fun s ↦ (u s).getD i.val 0) ∈ polynomials)
    (F : ∀ s : ℂ, T.Evaluations (u s)) (x : B) :
    (fun s ↦ (F s).forward x) ∈ polynomials := by
  have h := projection_mem (fun _ hx _ hy ↦ v.tangent_bracket hx hy)
    v.tangent_generates hu F (v.antipode.op x)
  have he : (fun s ↦ (F s).forward x) = projections F (v.antipode.op x) := by
    funext s
    change _ = (F s).backward _
    rw [← v.opposite, involutive v.antipode]
  exact he.symm ▸ h

theorem curve_eval (H : v.HarishChandra C) (z : Z) (u : ℂ → List ℂ)
    (n : ∀ s, (u s).length = S.sig.dim/2)
    (hu : ∀ i : Fin (S.sig.dim/2), (fun s ↦ (u s).getD i.val 0) ∈ polynomials) :
    (fun s ↦ C.eval (u s) z) ∈ polynomials := by
  choose F hF using (fun s : ℂ ↦ H.evaluations (u s) (n s))
  have he : (fun s ↦ C.eval (u s) z) =
      fun s ↦ (F s).forward (C.incl z) := funext fun s ↦ ((hF s).1 z).symm
  rw [he]
  exact forward_mem hu F _

theorem affine_eval (H : v.HarishChandra C) (z : Z) (a b : Fin (S.sig.dim/2) → ℂ) :
    (fun s : ℂ ↦ C.eval (List.ofFn fun i ↦ a i + s * b i) z) ∈ polynomials := by
  apply curve_eval H z _ (fun s ↦ List.length_ofFn)
  intro i
  have e : (fun s : ℂ ↦ (List.ofFn fun j ↦ a j + s * b j).getD i.val 0) =
      (fun s : ℂ ↦ a i + s * b i) := by
    funext s
    simp [List.getD_eq_getElem?_getD,i.prop]
  rw [e]
  exact polynomials.add_mem (scalar _) (polynomials.mul_mem variable_mem (scalar _))

theorem separate (H : v.HarishChandra C) (z : Z) :
    Separate (S.sig.dim/2) (fun l ↦ C.eval l z) := by
  intro l r e
  exact curve_eval H z (fun s ↦ l ++ s :: r) (fun _ ↦ by
    rw [List.length_append,List.length_cons];omega) (fun i ↦ coordinate_mem l r i.val)

/-- A normalized coefficient at a highest weight. Only Lie generators
enter the three eigenvector relations. -/
structure Highest {n : ℕ} {g : Submodule ℂ B} (T : Triangle g n)
    (l : List ℂ) (f : Module.Dual ℂ B) : Prop where
  unit : f 1 = 1
  pos : ∀ (p : T.upper) x, f (x * p.val) = 0
  neg : ∀ (m : T.lower) x, f (m.val * x) = 0
  shift : ∀ (t : T.torus) x, f (x * t.val) = (T.weight l t - T.rho t) * f x

theorem Highest.unique {n : ℕ} {T : Triangle v.tangent n} {l : List ℂ}
    {f f' : Module.Dual ℂ B} (hf : Highest T l f) (hf' : Highest T l f') : f = f' := by
  let F := (f-f').comp v.antipode.op
  have hF (x : B) : F x = f (v.antipode.op x) - f' (v.antipode.op x) := rfl
  have hz (x : B) : F x = 0 := by
    refine T.vanishing (fun _ hx _ hy ↦ v.tangent_bracket hx hy)
      v.tangent_generates F ?_ ?_ ?_ ?_ x
    · rw [hF,v.antipode.one,hf.unit,hf'.unit,sub_self]
    · intro p y
      rw [hF,v.antipode.product,v.skew_tangent (T.pos p.prop),mul_neg,map_neg,map_neg,
        hf.pos,hf'.pos,sub_self]
    · intro m y
      rw [hF,v.antipode.product,v.skew_tangent (T.neg m.prop),neg_mul,map_neg,map_neg,
        hf.neg,hf'.neg,sub_self]
    intro t y hy
    rw [hF,sub_eq_zero] at hy
    rw [hF,v.antipode.product,v.skew_tangent (T.diag t.prop),mul_neg,map_neg,map_neg,
      hf.shift,hf'.shift,hy,sub_self]
  ext x
  have h := hz (v.antipode.op x)
  rwa [hF,involutive v.antipode,sub_eq_zero] at h

theorem Highest.eval (H : v.HarishChandra C) {l : List ℂ}
    (hl : l.length = S.sig.dim/2) {f : Module.Dual ℂ B}
    (hf : Highest H.roots l f) (z : Z) : f (C.incl z) = C.eval l z := by
  obtain ⟨F,h,_⟩ := H.evaluations l hl
  have he : Highest H.roots l F.forward := ⟨F.first,F.pos,F.neg,F.shift⟩
  rw [hf.unique he,h z]

end BMSZ.Howe.CenterTransfer
