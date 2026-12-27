import CombUnipotent.Theory.FineMatrixGrade
import CombUnipotent.Analysis.OpenCellCompactMetaplecticSquare

/-! # The metaplectic compact square and its two Levi sheets -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
namespace Model
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)

theorem kernel_levi (k : D.compact) (hk : D.act k = 1) :
    ∃ h : (D.parabolic F e).comap D.compact.subtype,
      h.val = k ∧ D.compactLevi F e h = 1 := by
  have hr : D.Restricts F e k 1 := by
    intro x
    change (D.act k).val (F.inl x) = F.inl (toCoord e 1 *ᵥ x)
    rw [hk,map_one,Matrix.one_mulVec]
    rfl
  let h : (D.parabolic F e).comap D.compact.subtype := ⟨k,1,hr⟩
  exact ⟨h,rfl,D.unique F e (D.levi_restricts F e (FineSections.toParabolic _ _ h)) hr⟩

theorem kernel_rho (k : D.compact) (hk : D.act k = 1) : D.rho F k = 1 := by
  apply Matrix.mulVec_injective
  funext x
  change D.matrix F k *ᵥ x = _
  rw [D.matrix_apply,hk,Matrix.one_mulVec]
  exact F.section_ x

end Model

namespace Native
open ClassicalGroup.NativeMiddle

variable (S : ClassicalGroup) (d : S.CoverData)
    (hm : S.sig.kind = .M) (hp : S.sig.p = n) (hq : S.sig.q = n)

/-- The actual compact line of the native cover. -/
def character : (full S).compact →* ℂ :=
  (MonoidHom.snd _ _).comp (compactPair d)

theorem character_continuous (hm : S.sig.kind = .M) : Continuous (character S d) :=
  continuous_snd.comp (compactPair_embedding d hm).continuous

/-- The positive-grade line squares to the determinant of the matrix
representation used in the compact multiplicity test. -/
theorem half : FineExterior.Half ((full S).rho (symplectic S (.inl hm) hp hq))
    (character S d) := by
  intro k
  let F := symplectic S (.inl hm) hp hq
  have hf : F.Positive := Frame.classified_positive _ _ _ _ (Frame.symplectic_positive n)
  have hn : S.space.gradingSignature.1 = n := by rw [S.native.matched.signature,hp]
  rw [F.det_rho _ hf hn]
  exact d.standard.line.square hm _ k.property

include hm in
theorem deck : ∃ k : (full S).compact, (full S).act k = 1 ∧ character S d k = -1 := by
  have he : (-1 : ℂ)^2 = gradeDet S.native.defining (1 : S.native.K).val := by
    rw [gradeDet_kernel]
    · norm_num
    · exact map_one _
  obtain ⟨k,hk⟩ := compactPair_image d hm 1 (-1) (by norm_num) he
  refine ⟨k,?_,congrArg Prod.snd hk⟩
  have h : S.native.cover.proj k = S.native.cover.proj 1 := congrArg Prod.fst hk
  change S.matrix.rep (S.native.cover.proj k) = 1
  rw [h,map_one,map_one]

/-- Every genuine orthogonal Levi element occurs in the actual compact
intersection, including the nontrivial deck element in rank zero. -/
theorem lift_onto (F : Frame S.space n) (e : Fin n ≃ Slots b)
    (hχ : FineExterior.Half ((full S).rho F) (character S d))
    (hm : S.sig.kind = .M) (x : GLUnitary.cover (Slots b)) (q : standard b ℝ)
    (ho : FineExterior.Orth q) (he : GLUnitary.projection _ x = q.val) :
    ∃ h, ((full S).projection F e).lift hχ h = x := by
  obtain ⟨z,hz,hc⟩ := deck S d hm
  obtain ⟨h,hk,hh⟩ := (full S).kernel_levi F e z hz
  exact ((full S).projection F e).onto_cover hχ h hh
    ((congrArg (character S d) hk).trans hc) x q ho he

end Native

end BMSZ.Theory.FineMatrix
