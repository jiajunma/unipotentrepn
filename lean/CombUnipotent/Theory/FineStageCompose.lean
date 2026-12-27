import CombUnipotent.Theory.FineStageVector

/-! # Compact induction in stages for the finite right translates -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

variable {G M K H : Type} [Group G] [Group M] [Group K] [Group H]
    [TopologicalSpace K] {i : K →* G} {r : H →* K} {b : H →* M} {a : H →* ℂ}
    {X : Action M} {Y : Action G}

/-- Vector-valued compact sections. Smoothness here is exactly the
weak directional condition of the induction in stages. -/
structure Vector (i : K →* G) (r : H →* K) (b : H →* M) (a : H →* ℂ)
    (X : Action M) (Y : Action G) where
  eval : K → Y.V →ₗ[ℂ] X.V
  separates : ∀ {v w}, (∀ k, eval k v = eval k w) → v = w
  translate : ∀ k x v, eval x (Y.act (i k) v) = eval (x*k) v
  covariant : ∀ h x v, eval (r h * x) v = a h • X.act (b h) (eval x v)
  directions : Set (ℝ → K)
  valid : ∀ d ∈ directions, Direction d
  extend : ∀ f : K → X.V, SmoothInduction.Smooth directions f →
    (∀ h k, f (r h*k) = a h • X.act (b h) (f k)) → ∃ v, ∀ k, eval k v = f k

variable [IsTopologicalGroup K] [CompactSpace K]

/-- For a one-dimensional inducing model, vector sections recover the
scalar picture on the original parabolic. -/
def Vector.line {χ : M →* ℂ} (R : Vector i r b a (GLUnitary.line χ) Y) :
    Picture i r (fun u ↦ a u * χ (b u)) Y where
  eval := R.eval
  separates := R.separates
  translate := R.translate
  covariant u k v := by
    change R.eval _ _ = _
    rw [R.covariant,mul_assoc]
    rfl
  extend f hc hf he := by
    have hs : SmoothInduction.Smooth R.directions f := by
      simpa using smooth (LinearMap.proj 1) hc hf R.valid
    exact R.extend f hs (fun h k ↦ (he h k).trans (mul_assoc _ _ _))

variable {W L N : Type} [Group W] [Group L] [Group N] [TopologicalSpace W] [T2Space W]
    [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
    {p : H →* W} {j : L →* W} {s : N →* H} {t : N →* L}
    {w : W →* M} {β : L →* ℂ}

/-- Induction in stages at the level needed for the fine multiplicity
test. The inner compact quotient may have a nontrivial kernel. -/
def Square.compose (d : Square p j s t)
    (P : Picture w j β X) (R : Vector i r (w.comp p) a X Y)
    (hr : Continuous r) (hp : Continuous p) (ha : Continuous a) :
    Picture i (r.comp s) (fun z ↦ a (s z) * β (t z)) Y where
  eval k := (P.eval 1).comp (R.eval k)
  separates := by
    intro v v' h
    apply R.separates
    intro k
    apply Square.read_injective P a d.onto
    funext u
    have he : P.eval 1 (R.eval (r u*k) v) = P.eval 1 (R.eval (r u*k) v') := h _
    rw [R.covariant,R.covariant,map_smul,map_smul,MonoidHom.comp_apply,P.translate,P.translate,
      one_mul] at he
    exact he
  translate k x v := congrArg (P.eval 1) (R.translate k x v)
  covariant z k v := by
    change P.eval 1 (R.eval (r (s z)*k) v) = _
    rw [R.covariant,map_smul,smul_eq_mul,MonoidHom.comp_apply,P.translate,one_mul,d.commute,
      ← mul_one (j (t z)),P.covariant,mul_assoc]
    rfl
  extend f hc hf h := by
    obtain ⟨v,hs,he,hv⟩ := d.realize P hr hp ha hc hf h R.valid
    obtain ⟨u,hu⟩ := R.extend v hs he
    exact ⟨u,fun k ↦ (congrArg (P.eval 1) (hu k)).trans (hv k)⟩

end BMSZ.Theory.FineStage
