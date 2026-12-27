import CombUnipotent.Analysis.PrincipalWittReverse

/-!
# The restricted doubled target in the normalization of Definition 7.2
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg QuaternionicBoundary

def embedded (h : Ostar) : Coord 2 := pad 1 (orthCoord.coord h)

variable {J : Type*} [TopologicalSpace J] {W : Oscillator (Sp × Ostar) 8}
  (D : Frames (J := J) W) (hv : Vacuum.Spherical W.vacuum)
  {p q : Seminorm ℂ Tensor} {c : ℝ} (I : MatrixIntegral ds (source W) (source W) p q c)
  {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 5 Ξ)

include hΞ

theorem embedded_iff (η : ℝ) :
    Nonempty (ReducedBound I.form (moveRight W) embedded 2 η Ξ) ↔
      Nonempty (ReducedBound I.form (moveRight W) orthCoord.coord
        2 (η+4) (orth.xi (dk .orthogonal))) := by
  constructor
  · rintro ⟨L⟩
    exact ⟨⟨L.act,L.act_mk,L.P,L.Q,L.hp,L.hq,L.majorant ∘ pad 1,fun _ ↦ L.pos _,
      restrict_bound (M := 4) (by norm_num) orthHC
        (by rw [show (1:ℝ)+4=5 by norm_num]; exact hΞ)
        L.growth (pad 1) (mass_pad 1) (moment_pad 1),L.estimate⟩⟩
  · rintro ⟨L⟩
    obtain ⟨A,k,hA,h⟩ := (isBounded_iff (by norm_num : (0:ℝ) ≤ 2) orthHC).mp L.growth
    let V := fun x : Coord 2 ↦ A * poly k x * exp (growth (2/2) 4 5 η x)
    have hp (x : Coord 2) : 0 < V x := by
      have hm := mass_nonneg x
      unfold V poly
      positivity
    refine ⟨⟨L.act,L.act_mk,L.P,L.Q,L.hp,L.hq,V,hp,
      (isBounded_iff (by norm_num : (0:ℝ) ≤ 2) hΞ).mpr ⟨A,k,hA,fun _ ↦ le_rfl⟩,?_⟩⟩
    intro y u v
    refine (L.estimate y u v).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
    refine (h _).trans_eq ?_
    simp only [V,embedded,growth,BMSZ.Analysis.rho,poly,mass_pad,moment_pad]
    ring_nf

include D hv

theorem reverse_ambient [CompactSpace J] :
    ∃ (p q : Seminorm ℂ Tensor) (c : ℝ) (I : MatrixIntegral ds (source W) (source W) p q c),
      0 < c ∧
      let X := {η : ℝ | Nonempty (ReducedBound I.form (moveRight W) embedded 2 η Ξ)}
      IsGreatest X (-3) ∧ ¬ ∃ (μ η a : ℝ) (L : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
        IsBounded 2 μ (orth.xi (dk .orthogonal)) L ∧ (∀ y, 1 ≤ a * L (orthCoord.coord y)) ∧
        η ∈ X := by
  obtain ⟨p,q,c,I,hc,hI⟩ := reverse_native D hv
  refine ⟨p,q,c,I,hc,⟨(embedded_iff I hΞ _).mpr ?_,?_⟩,?_⟩
  · rw [show (-3:ℝ) + 4 = 1 by norm_num]
    exact hI.1
  · intro η hη
    have h := hI.2 ((embedded_iff I hΞ η).mp hη)
    change η+4 ≤ 1 at h
    linarith
  · rintro ⟨μ,η,a,L,he,ha,hl,h1,hη⟩
    obtain ⟨Z⟩ := (embedded_iff I hΞ η).mp hη
    exact no_native D hv I μ (η+4) a L (by linarith) ha hl h1 Z

end BMSZ.Analysis.Principal.Model.QMat
