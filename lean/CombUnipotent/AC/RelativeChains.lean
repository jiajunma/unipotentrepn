import CombUnipotent.AC.RelativeExterior

/-! # Descending the two arrows through compact differences -/

noncomputable section
namespace BMSZ.AC.Relative
open Module TensorProduct Representation
open scoped TensorProduct

variable {L U G : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup U] [Module ℂ U] [Group G]

variable (T : Operators G L U)

namespace Operators

def wedge : Representation ℂ G (⋀[ℂ]^2 L) where
  toFun g := exteriorPower.map 2 (T.adj g)
  map_one' := by
    rw [map_one]
    exact exteriorPower.map_id
  map_mul' g k := by
    rw [map_mul]
    exact exteriorPower.map_comp (T.adj k) (T.adj g)

def one : Representation ℂ G (L ⊗[ℂ] U) := T.adj.tprod T.coeff

def two : Representation ℂ G ((⋀[ℂ]^2 L) ⊗[ℂ] U) := T.wedge.tprod T.coeff

theorem one_apply (g : G) (B : L) (u : U) :
    T.one g (B ⊗ₜ[ℂ] u) = T.adj g B ⊗ₜ[ℂ] T.coeff g u := rfl

theorem two_apply (g : G) (w : Fin 2 → L) (u : U) :
    T.two g (exteriorPower.ιMulti ℂ 2 w ⊗ₜ[ℂ] u) =
      exteriorPower.ιMulti ℂ 2 (T.adj g ∘ w) ⊗ₜ[ℂ] T.coeff g u := by
  change exteriorPower.map 2 (T.adj g) (exteriorPower.ιMulti ℂ 2 w) ⊗ₜ[ℂ] T.coeff g u = _
  rw [exteriorPower.map_apply_ιMulti]

theorem cov_first (g : G) (v : L ⊗[ℂ] U) :
    T.first (T.one g v) = T.coeff g (T.first v) := by
  induction v using TensorProduct.inductionOn with
  | tmul B u => exact (T.cov g B u).symm
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem wedge_induction {P : (⋀[ℂ]^2 L) ⊗[ℂ] U → Prop}
    (h : ∀ (w : Fin 2 → L) u, P (exteriorPower.ιMulti ℂ 2 w ⊗ₜ[ℂ] u))
    (ha : ∀ x y, P x → P y → P (x+y)) (v : (⋀[ℂ]^2 L) ⊗[ℂ] U) : P v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => exact ha _ _ hx hy
  | tmul a u =>
    have hp : a ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ 2 (M := L))) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    suffices ∀ x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ 2 (M := L))),
        ∀ y : U, P (x ⊗ₜ[ℂ] y) from this a hp u
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨w,rfl⟩ := hx; exact h w
    | zero =>
      intro y
      simpa only [zero_tmul,tmul_zero] using h (fun _ ↦ 0) 0
    | add x y _ _ hx hy => intro z; rw [add_tmul]; exact ha _ _ (hx z) (hy z)
    | smul c x _ hx => intro y; rw [smul_tmul]; exact hx _

theorem cov_second (g : G) (v : (⋀[ℂ]^2 L) ⊗[ℂ] U) :
    T.second (T.two g v) = T.one g (T.second v) := by
  refine wedge_induction (P := fun z ↦ T.second (T.two g z) = T.one g (T.second z)) ?_ ?_ v
  · intro w u
    rw [T.two_apply,T.second_apply,T.second_apply,map_sub,T.one_apply,T.one_apply,T.cov,T.cov]
    rfl
  intro x y hx hy
  rw [map_add,map_add,hx,hy,map_add,map_add]

def d₁ : Coinvariants T.one →ₗ[ℂ] Coinvariants T.coeff :=
  Coinvariants.lift T.one ((Coinvariants.mk T.coeff).comp T.first) fun g ↦ by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply,T.cov_first,Coinvariants.mk_self_apply]

/-- Pass any covariant arrow to the quotient by compact differences. -/
def quotientMap {D A : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ G D) (σ : Representation ℂ G A)
    (f : D →ₗ[ℂ] A) (h : ∀ g z, f (ρ g z) = σ g (f z)) :
    Coinvariants ρ →ₗ[ℂ] Coinvariants σ :=
  Coinvariants.lift ρ ((Coinvariants.mk σ).comp f) fun g ↦ by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply,h,Coinvariants.mk_self_apply]

abbrev C₂ := Coinvariants (k := ℂ) (V := (⋀[ℂ]^2 L) ⊗[ℂ] U) T.two

def d₂ :=
  quotientMap (G := G) (D := (⋀[ℂ]^2 L) ⊗[ℂ] U) (A := L ⊗[ℂ] U) T.two T.one T.second T.cov_second

theorem d₁_mk (u : L ⊗[ℂ] U) :
    T.d₁ (Coinvariants.mk _ u) = Coinvariants.mk _ (T.first u) := rfl

theorem d₂_mk (u : (⋀[ℂ]^2 L) ⊗[ℂ] U) :
    T.d₂ (Coinvariants.mk (k := ℂ) (V := (⋀[ℂ]^2 L) ⊗[ℂ] U) T.two u) =
      Coinvariants.mk _ (T.second u) := rfl

theorem chain_of_commutator (h : ∀ B D u, Coinvariants.mk T.coeff
    (T.act B (T.act D u) - T.act D (T.act B u)) = 0)
    (x : T.C₂) :
    T.d₁ (T.d₂ x) = 0 := by
  refine Coinvariants.induction_on x fun z ↦ ?_
  rw [T.d₂_mk,T.d₁_mk]
  refine wedge_induction (P := fun v ↦ Coinvariants.mk T.coeff (T.first (T.second v)) = 0)
    ?_ ?_ z
  · intro w u
    rw [T.commutator]
    exact h _ _ _
  intro v w hv hw
  rw [map_add,map_add,map_add,hv,hw,zero_add]

end Operators

end BMSZ.AC.Relative
