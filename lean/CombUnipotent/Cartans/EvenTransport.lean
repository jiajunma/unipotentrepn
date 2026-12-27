import CombUnipotent.Cartans.EvenLetters

/-! # Transport of the imaginary line with two compact signatures -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Representation
variable {T A I J B G U V : Type} {s r : ℕ}

theorem move_incl (p : T ≃ I) (q : A ≃ J) (x : Normal T A s r) :
    incl (moveReal p q x) =
      rename (axisMap (Fin (s+r)) (Fin 0) p q) (incl x) :=
  moveReal_incl p q (compactMap x)

theorem move_sign [Fintype T] [Fintype I] (p : T ≃ I) (q : A ≃ J)
    (x : Normal T A s r) (a : Bool) :
    sign _ _ _ _ a (moveReal p q x) = sign _ _ _ _ a x := by
  cases a
  · rw [sign_D,sign_D,signD,signD]
    congr 1
    rw [← p.prod_comp (fun i ↦ (moveReal p q x).1.1.1.val.ε (i,false))]
    exact prod_congr rfl fun i _ ↦ rename_sign (doubleMap p) x.1.1.1.val (i,false)
  · rw [sign_quat,sign_quat,moveReal_sign]

namespace Packet

open CartanB.Frame (adjust adjust_apply adjust_square transport)

variable {e : B ⊕ G ≃ Space T A (s+r)} {f : U ⊕ V ≃ Space I J (s+r)}
private theorem right_square {K : Type} [Group K] (x y z w : K) :
    x * y = y * (z * w * z⁻¹) ↔ x * (y*z) = (y*z) * w := by
  rw [← mul_assoc y,← mul_assoc y,eq_mul_inv_iff_mul_eq,mul_assoc x]

private theorem left_square {K : Type} [Group K] (x y z w b c : K) (h : b*c = w*b) :
    (z*x*z⁻¹) * (z*y*b) = (z*y*b)*c ↔ x*y = y*w := by
  rw [mul_assoc (z*y),h,← mul_assoc (z*y),
    ← mul_assoc (z*x*z⁻¹),← mul_assoc (z*x*z⁻¹),inv_mul_cancel_right,
    mul_left_inj,mul_assoc,mul_assoc z y,mul_right_inj]

variable (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)
  (v : Packet s r e) (z : Packet s r f) (d : Normal I J s r)

theorem match_exists (h : d • v.data.reindex p.symm q.symm = z.data) :
    ∃ u : Cross U V, z.chart * block f u =
      incl d * rename (axisMap (Fin (s+r)) (Fin 0) p q) v.chart * adjust e f p q b c := by
  let M := incl d * rename (axisMap (Fin (s+r)) (Fin 0) p q) v.chart * adjust e f p q b c
  have hm (i : B ⊕ G) : goodAt false z.data (M.π (f (Equiv.sumCongr b c i))) = i.isRight := by
    unfold M
    rw [mul_perm,mul_perm,Perm.mul_apply,Perm.mul_apply,adjust_apply,rename_perm,← h,
      preserves,reindex_good,v.raw.compatible]
  have hf : Wreath.Fixes (coloring f) (z.chart⁻¹ * M).π := by
    intro i
    obtain ⟨k,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := (Equiv.sumCongr b c).surjective k
    obtain ⟨l,hl⟩ := f.surjective (z.chart.π.symm (M.π (f (Equiv.sumCongr b c j))))
    change coloring f (z.chart.π.symm (M.π (f (Equiv.sumCongr b c j)))) = _
    rw [← hl,coloring_apply,coloring_apply,← z.raw.compatible,hl,apply_symm_apply,hm]
    cases j <;> rfl
  obtain ⟨u,hu⟩ := (block_range _ _).mpr hf
  exact ⟨u,by rw [hu,mul_inv_cancel_left]⟩

theorem match_square (h : d • v.data.reindex p.symm q.symm = z.data)
    (u : Cross U V) (hu : z.chart * block f u =
      incl d * rename (axisMap (Fin (s+r)) (Fin 0) p q) v.chart * adjust e f p q b c)
    (w : Cross B G) (g : Normal T A s r) :
    v.Returns w g ↔ z.Returns (u * transport b c w * u⁻¹) (d * moveReal p q g * d⁻¹) := by
  apply and_congr
  · rw [← h, mul_smul,inv_smul_smul,mul_smul,(MulAction.injective d).eq_iff,
      ← Assignment.reindex_smul]
    exact (Assignment.reindex_injective p q).eq_iff.symm
  · rw [map_mul (block f),map_mul (block f),map_inv (block f),right_square,hu,
      map_mul incl,map_mul incl,map_inv incl,move_incl,
      left_square _ _ _ _ _ _ (adjust_square e f p q b c w),← map_mul,← map_mul]
    exact (signedCongr (axisMap (Fin (s+r)) (Fin 0) p q)).injective.eq_iff.symm


variable [Fintype T] [Fintype I] [Fintype B] [Fintype G] [Fintype U] [Fintype V]

theorem orbit_character (a₀ : Bool)
    (h : ∃ y : Normal I J s r, y • v.data.reindex p.symm q.symm = z.data) (w : Cross B G) :
    (v.orbitLine a₀).induced.character w = (z.orbitLine a₀).induced.character (transport b c w) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu⟩ := match_exists p q b c v z a ha
  let ρ := transport b c
  let D := ρ.toEquiv.trans (MulAut.conj u).toEquiv
  let N := fun g ↦ a * moveReal p q g * a⁻¹
  have he (w : Cross B G) (g : Normal T A s r) : v.Returns w g ↔ z.Returns (D w) (N g) :=
    match_square p q b c v z a ha u hu w g
  have hon : Function.Surjective N :=
    (MulAut.conj a).surjective.comp (moveReal_surjective p q)
  let small : v.Stab ≃ z.Stab := Equiv.subtypeEquiv D fun w ↦ by
    rw [returns_iff,returns_iff]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨N g,(he w g).mp hg⟩
    · rintro ⟨y,hy⟩
      obtain ⟨g,rfl⟩ := hon y
      exact ⟨g,(he w g).mpr hy⟩
  have hs (g : Normal T A s r) : sign I J s r a₀ (N g) = sign T A s r a₀ g := by
    have hr : sign I J s r a₀ (moveReal p q g) = sign T A s r a₀ g :=
      move_sign p q g a₀
    rw [← hr]
    unfold N
    rw [map_mul,map_mul,mul_comm (sign _ _ _ _ _ a),mul_assoc,← map_mul,mul_inv_cancel,
      map_one,mul_one]
  have ht : (ind (ρ.toMonoidHom.comp (v.orbitLine a₀).incl) (characterLine (v.orbitLine a₀).sign)).character =
      (z.orbitLine a₀).induced.character := by
    refine CrossAction.transport _ _ _ _ small u ?_ ?_
    · intro x
      change u * ρ x.val * u⁻¹ * u = u * ρ x.val
      rw [inv_mul_cancel_right]
    · intro x
      rw [line_char,line_char]
      change sign I J s r a₀ (z.conjugate (small x)) = sign T A s r a₀ (v.conjugate x)
      rw [← z.unique (small x) (N (v.conjugate x))
        ((he _ _).mp (v.returns_conjugate x)),hs]
  rw [← CrossAction.trans,CrossAction.along_iso ρ] at ht
  rw [← ht]
  change _ = (v.orbitLine a₀).induced.character (ρ.symm (ρ w))
  rw [MulEquiv.symm_apply_apply]

end Packet

end BMSZ.Counting.CartanD
