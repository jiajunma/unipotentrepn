import CombUnipotent.CountingProof.LegacySpecialOutput
import CombUnipotent.CountingProof.LegacyAttributes
import CombUnipotent.MYD.BDInverse

/-!
# The records of standalone.compute_all_pbp

The outer list contains untagged pairs of column tuples. The inner loop
adds both exterior signs in B, including when both tuples are empty.
-/

noncomputable section
namespace BMSZ.Counting.LegacySpecial
open DualPart BMSZ.Orbit
open LegacyTwist (packed signature epsilon signature_packed epsilon_packed packed_eq_iff_of_label)

variable {dp : DualPart} {γ δ : RootType} {τ : PBP}

def labels : RootType → List RootType
  | .Bplus | .Bminus => [.Bplus,.Bminus]
  | g => [g]

theorem mem_labels : δ ∈ labels γ ↔ ordinary δ = ordinary γ := by
  cases γ <;> cases δ <;> simp [labels,ordinary]

theorem labels_nodup (γ : RootType) : (labels γ).Nodup := by
  cases γ <;> simp [labels]

/-- Changing the exterior label does not change either diagram. -/
theorem retag (ht : τ ∈ atSelection dp γ ∅) (he : ordinary γ = ordinary δ) :
    ∃ υ ∈ atSelection dp δ ∅, packed υ = packed τ := by
  by_cases ha : γ = δ
  · exact ⟨τ,ha ▸ ht,rfl⟩
  obtain ⟨hg,hp,hq⟩ := (mem_atSelection ..).mp ht
  have hs : (γ = .Bplus ∧ δ = .Bminus) ∨ (γ = .Bminus ∧ δ = .Bplus) := by
    cases γ <;> cases δ <;> simp_all [ordinary]
  have hb : τ.γ = .Bplus ∨ τ.γ = .Bminus := by rw [hg]; tauto
  refine ⟨τ.swapBplusBminus hb,(mem_atSelection ..).mpr ?_,rfl⟩
  rw [← shapes_of_ordinary he]
  refine ⟨?_,hp,hq⟩
  change (if τ.γ = .Bplus then RootType.Bminus else .Bplus) = δ
  rw [hg]
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

abbrev Record := DRC × RootType × (ℕ × ℕ) × Fin 2

def report (a : DRC × RootType) : Record :=
  (a.1,a.2,signature a.1 a.2,epsilon a.1)

def rowOf (τ : PBP) : Record := (packed τ,τ.γ,τ.signature,τ.epsilon)

theorem report_packed (τ : PBP) : report (packed τ,τ.γ) = rowOf τ := by
  simp [report,rowOf,signature_packed,epsilon_packed]

theorem row_injective : Function.Injective rowOf := by
  intro t u h
  have he : t.γ = u.γ := congrArg (fun a : Record ↦ a.2.1) h
  exact (packed_eq_iff_of_label he).mp (congrArg Prod.fst h)

def records (dp : DualPart) (γ : RootType) : List Record :=
  ((selected dp γ ∅) ×ˢ labels γ).map report

def computeAllPBP (dp : DualPart) (γ : RootType) : Option (List Record) :=
  (drcs dp γ).map fun ds ↦ (ds ×ˢ labels γ).map report

theorem computeAllPBP_eq (h : OrbitInput dp γ) :
    computeAllPBP dp γ =
      if γ = .D ∧ dp = [] then none else some (records dp γ) := by
  rw [computeAllPBP,drcs_eq,h.regular]
  split <;> rfl

theorem nodup_records (dp : DualPart) (γ : RootType) : (records dp γ).Nodup := by
  refine ((selected_nodup dp γ ∅).product (labels_nodup γ)).map ?_
  intro a b he
  exact Prod.ext (congrArg (fun s : Record ↦ s.1) he) (congrArg (fun s : Record ↦ s.2.1) he)

theorem length_records (h : OrbitInput dp γ) :
    (records dp γ).length = countPBP dp γ * (labels γ).length := by
  rw [records,List.length_map,List.length_product,
    selected_length h (Finset.mem_powerset.mpr (Finset.empty_subset _))]

theorem mem_records (dp : DualPart) (γ : RootType) (z : Record) :
    z ∈ records dp γ ↔ ∃ τ, ordinary τ.γ = ordinary γ ∧
      τ ∈ atSelection dp τ.γ ∅ ∧ rowOf τ = z := by
  constructor
  · intro hz
    obtain ⟨⟨d,g⟩,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hd,hg⟩ := List.mem_product.mp hm
    have ho := mem_labels.mp hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ((selected_perm dp γ ∅).mem_iff.mp hd)
    obtain ⟨u,hu,he⟩ := retag ht ho.symm
    have hl := ((mem_atSelection ..).mp hu).1
    refine ⟨u,hl ▸ ho,?_,?_⟩
    · rwa [hl]
    · rw [← report_packed,he,hl]
  · rintro ⟨u,ho,hu,rfl⟩
    obtain ⟨t,ht,he⟩ := retag hu ho
    apply List.mem_map.mpr
    refine ⟨(packed u,u.γ),List.mem_product.mpr ⟨?_,mem_labels.mpr ho⟩,report_packed u⟩
    exact (selected_perm dp γ ∅).mem_iff.mpr (List.mem_map.mpr ⟨t,ht,he⟩)

end BMSZ.Counting.LegacySpecial
