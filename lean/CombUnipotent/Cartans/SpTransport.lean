import CombUnipotent.Cartans.SpLines

/-! # Coordinate transport with compact permutations and both residue conventions -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans Representation

variable {T A I J B G U V : Type} {k : ℕ} {m : Bool}

def moveNormal (p : T ≃ I) (q : A ≃ J) (x : Normal T A k) : Normal I J k :=
  ((movePairs p x.1.1,rename q x.1.2),x.2)

theorem moveNormal_onto (p : T ≃ I) (q : A ≃ J) :
    Function.Surjective (moveNormal (k := k) p q) := by
  intro y
  exact ⟨moveNormal p.symm q.symm y,Prod.ext (Prod.ext
    (Subtype.ext (rename_symm (doubleMap p).symm y.1.1.val)) (rename_symm q.symm y.1.2)) rfl⟩

theorem moveNormal_incl (p : T ≃ I) (q : A ≃ J) (x : Normal T A k) :
    includeNormal (moveNormal p q x) =
      rename (axisMap (Fin k) (Fin 0) p q) (includeNormal x) :=
  moveReal_incl p q (expand x)

theorem moveNormal_smul (p : T ≃ I) (q : A ≃ J) (x : Normal T A k) (v : Assignment T A) :
    (x • v).reindex p.symm q.symm = moveNormal p q x • v.reindex p.symm q.symm :=
  Assignment.reindex_smul p q (expand x) v

theorem reindex_good (p : T ≃ I) (q : A ≃ J) (x : Assignment T A) (i : Space T A k) :
    goodAt m (x.reindex p.symm q.symm) (axisMap (Fin k) (Fin 0) p q i) = goodAt m x i := by
  rcases i with ⟨i,b⟩|(a|j) <;> simp [goodAt,halves,axisMap,doubleMap,Assignment.reindex]

namespace ParameterFrame

open CartanB.Frame (adjust adjust_apply adjust_square transport)

variable {e : B ⊕ G ≃ Space T A k} {f : U ⊕ V ≃ Space I J k}
private theorem right_square {K : Type} [Group K] (x y z w : K) :
    x * y = y * (z * w * z⁻¹) ↔ x * (y*z) = (y*z) * w := by
  rw [← mul_assoc y,← mul_assoc y,eq_mul_inv_iff_mul_eq,mul_assoc x]

private theorem left_square {K : Type} [Group K] (x y z w b c : K) (h : b*c = w*b) :
    (z*x*z⁻¹) * (z*y*b) = (z*y*b)*c ↔ x*y = y*w := by
  rw [mul_assoc (z*y),h,← mul_assoc (z*y),
    ← mul_assoc (z*x*z⁻¹),← mul_assoc (z*x*z⁻¹),inv_mul_cancel_right,
    mul_left_inj,mul_assoc,mul_assoc z y,mul_right_inj]

variable (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)
  (v : ParameterFrame m e) (z : ParameterFrame m f) (d : Normal I J k)

theorem match_exists (h : d • v.data.reindex p.symm q.symm = z.data) :
    ∃ u : Cross U V, z.chart * block f u =
      includeNormal d * rename (axisMap (Fin k) (Fin 0) p q) v.chart * adjust e f p q b c := by
  let M := includeNormal d * rename (axisMap (Fin k) (Fin 0) p q) v.chart * adjust e f p q b c
  have hm (i : B ⊕ G) : goodAt m z.data (M.π (f (Equiv.sumCongr b c i))) = i.isRight := by
    unfold M
    rw [mul_perm,mul_perm,Perm.mul_apply,Perm.mul_apply,adjust_apply,rename_perm,← h,
      goodAt_image,reindex_good,v.compatible]
  have hf : Wreath.Fixes (coloring f) (z.chart⁻¹ * M).π := by
    intro i
    obtain ⟨k,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := (Equiv.sumCongr b c).surjective k
    obtain ⟨l,hl⟩ := f.surjective (z.chart.π.symm (M.π (f (Equiv.sumCongr b c j))))
    change coloring f (z.chart.π.symm (M.π (f (Equiv.sumCongr b c j)))) = _
    rw [← hl,coloring_apply,coloring_apply,← z.compatible,hl,apply_symm_apply,hm]
    cases j <;> rfl
  obtain ⟨u,hu⟩ := (block_range _ _).mpr hf
  exact ⟨u,by rw [hu,mul_inv_cancel_left]⟩

theorem match_square (h : d • v.data.reindex p.symm q.symm = z.data)
    (u : Cross U V) (hu : z.chart * block f u =
      includeNormal d * rename (axisMap (Fin k) (Fin 0) p q) v.chart * adjust e f p q b c)
    (w : Cross B G) (g : Normal T A k) :
    v.Returns w g ↔ z.Returns (u * transport b c w * u⁻¹) (d * moveNormal p q g * d⁻¹) := by
  apply and_congr
  · rw [← h, mul_smul,inv_smul_smul,mul_smul,(MulAction.injective d).eq_iff,
      ← moveNormal_smul]
    exact (Assignment.reindex_injective p q).eq_iff.symm
  · rw [map_mul (block f),map_mul (block f),map_inv (block f),right_square,hu,
      map_mul includeNormal,map_mul includeNormal,map_inv includeNormal,moveNormal_incl,
      left_square _ _ _ _ _ _ (adjust_square e f p q b c w),← map_mul,← map_mul]
    exact (signedCongr (axisMap (Fin k) (Fin 0) p q)).injective.eq_iff.symm


variable [Fintype T] [Fintype I] [Fintype B] [Fintype G] [Fintype U] [Fintype V]

theorem orbit_character
    (h : ∃ y : Normal I J k, y • v.data.reindex p.symm q.symm = z.data) (w : Cross B G) :
    v.orbitLine.induced.character w = z.orbitLine.induced.character (transport b c w) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu⟩ := match_exists p q b c v z a ha
  let ρ := transport b c
  let D := ρ.toEquiv.trans (MulAut.conj u).toEquiv
  let N := fun g ↦ a * moveNormal p q g * a⁻¹
  have he (w : Cross B G) (g : Normal T A k) : v.Returns w g ↔ z.Returns (D w) (N g) :=
    match_square p q b c v z a ha u hu w g
  have hon : Function.Surjective N :=
    (MulAut.conj a).surjective.comp (moveNormal_onto p q)
  let small : v.Stab ≃ z.Stab := Equiv.subtypeEquiv D fun w ↦ by
    rw [returns_iff,returns_iff]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨N g,(he w g).mp hg⟩
    · rintro ⟨y,hy⟩
      obtain ⟨g,rfl⟩ := hon y
      exact ⟨g,(he w g).mpr hy⟩
  have hs (g : Normal T A k) : imSign I J k (N g) = imSign T A k g := by
    have hr : imSign I J k (moveNormal p q g) = imSign T A k g :=
      moveReal_sign p q (expand g)
    rw [← hr]
    unfold N
    rw [map_mul,map_mul,mul_comm (imSign _ _ _ a),mul_assoc,← map_mul,mul_inv_cancel,
      map_one,mul_one]
  have ht : (ind (ρ.toMonoidHom.comp v.orbitLine.incl) (characterLine v.orbitLine.sign)).character =
      z.orbitLine.induced.character := by
    refine CrossAction.transport _ _ _ _ small u ?_ ?_
    · intro x
      change u * ρ x.val * u⁻¹ * u = u * ρ x.val
      rw [inv_mul_cancel_right]
    · intro x
      rw [line_char,line_char]
      change imSign I J k (z.conjugate (small x)) = imSign T A k (v.conjugate x)
      rw [← z.unique (small x) (N (v.conjugate x))
        ((he _ _).mp (v.returns_conjugate x)),hs]
  rw [← CrossAction.trans,CrossAction.along_iso ρ] at ht
  rw [← ht]
  change _ = v.orbitLine.induced.character (ρ.symm (ρ w))
  rw [MulEquiv.symm_apply_apply]

end ParameterFrame

end BMSZ.Counting.CartanSp
