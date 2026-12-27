import CombUnipotent.Theory.FineRefine

/-! # Descending a right finite compact function to each inner compact fibre -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

variable {K H W L N : Type} [Group K] [Group H] [Group W] [Group L] [Group N]
    {r : H →* K} {p : H →* W} {j : L →* W} {s : N →* H} {t : N →* L}
    {a : H →* ℂ} {β : L →* ℂ}

/-- The compact projection from the outer Levi intersection onto
the inner maximal compact, together with its pullback stabilizer. -/
structure Square (p : H →* W) (j : L →* W) (s : N →* H) (t : N →* L) : Prop where
  onto : Function.Surjective p
  commute : ∀ z, p (s z) = j (t z)
  lift : ∀ h l, p h = j l → ∃ z, s z = h ∧ t z = l

/-- Covariance of the desired scalar compact picture. -/
def Law (r : H →* K) (s : N →* H) (t : N →* L)
    (a : H →* ℂ) (β : L →* ℂ) (f : K → ℂ) : Prop :=
  ∀ z k, f (r (s z) * k) = (a (s z) * β (t z)) * f k

namespace Square
variable (d : Square p j s t) {f : K → ℂ} (h : Law r s t a β f)
include d h

theorem shift (u : H) (l : L) (he : p u = j l) (k : K) :
    f (r u * k) = (a u * β l) * f k := by
  obtain ⟨z,rfl,rfl⟩ := d.lift u l he
  exact h z k

theorem independent {u v : H} (he : p u = p v) (k : K) :
    a u⁻¹ * f (r u * k) = a v⁻¹ * f (r v * k) := by
  have hx : p (u*v⁻¹) = j 1 := by rw [map_mul,he,map_inv,mul_inv_cancel,map_one]
  have hy := d.shift h _ _ hx (r v * k)
  rw [← mul_assoc,← map_mul,inv_mul_cancel_right,map_one,mul_one] at hy
  rw [hy,← mul_assoc,← map_mul,inv_mul_cancel_left]

/-- Use any set-theoretic section. The values are independent of its
choice by the covariance of the original function. -/
def restrict (p : H →* W) (r : H →* K) (a : H →* ℂ) : (K → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun f w := a (Function.invFun p w)⁻¹ * f (r (Function.invFun p w))
  map_add' _ _ := by funext w; exact mul_add _ _ _
  map_smul' _ _ := by funext w; exact mul_left_comm _ _ _

def fibre (r : H →* K) (p : H →* W) (a : H →* ℂ) (f : K → ℂ) (k : K) : W → ℂ :=
  restrict p r a (fun x ↦ f (x*k))

theorem fibre_apply (u : H) (k : K) : fibre r p a f k (p u) = a u⁻¹ * f (r u * k) :=
  d.independent h (Function.rightInverse_invFun d.onto _) k

theorem fibre_covariant (k : K) (l : L) (w : W) :
    fibre r p a f k (j l * w) = β l * fibre r p a f k w := by
  obtain ⟨u,hu⟩ := d.onto (j l)
  obtain ⟨v,rfl⟩ := d.onto w
  rw [← hu,← map_mul,d.fibre_apply h,d.fibre_apply h,map_mul,mul_assoc,d.shift h u l hu,
    mul_inv_rev,map_mul]
  calc
    a v⁻¹ * a u⁻¹ * (a u * β l * f (r v * k)) =
        a u⁻¹ * a u * (β l * (a v⁻¹ * f (r v * k))) := by ring
    _ = _ := by rw [← map_mul,inv_mul_cancel,map_one,one_mul]

theorem fibre_finite (hf : RightFinite f) (k : K) : RightFinite (fibre r p a f k) := by
  obtain ⟨V,hV,hv⟩ := hf
  let R := restrict p r a
  refine ⟨V.map R,Module.Finite.map _ _,fun w ↦ ?_⟩
  obtain ⟨v,rfl⟩ := d.onto w
  have he : (fun x ↦ fibre r p a f k (x*p v)) =
      a v⁻¹ • R (fun x ↦ f (x*(r v*k))) := by
    funext x
    obtain ⟨u,rfl⟩ := d.onto x
    change fibre r p a f k (p u * p v) = a v⁻¹ * fibre r p a f (r v*k) (p u)
    rw [← map_mul,d.fibre_apply h,d.fibre_apply h,mul_inv_rev,map_mul,map_mul,mul_assoc,
      mul_assoc]
  rw [he]
  exact (V.map R).smul_mem _ ⟨_,hv _,rfl⟩

variable [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
    [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace W] [T2Space W]

theorem fibre_continuous (hr : Continuous r) (hp : Continuous p) (ha : Continuous a)
    (hf : Continuous f) (k : K) : Continuous (fibre r p a f k) := by
  rw [(hp.isClosedMap.isQuotientMap hp d.onto).continuous_iff]
  simp only [Function.comp_def,d.fibre_apply h]
  exact (ha.comp continuous_inv).mul (hf.comp (hr.mul continuous_const))

end Square

end BMSZ.Theory.FineStage
