import Unified.Local16.ScaledSite
import Unified.Theory03.PowerShortInterval
import Unified.Theory08.AtomicPhysicalAccess
import Unified.Local18.ManyPairReal

/-! Candidate v8, zoom-boundary-hits-proof, lower estimate.
The same actual law supplies descent, short survival and both factors of
the split at 1-b. The start and the box do not enter the choice of b. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory08
open Local17.Physical Theory03.Forward

universe v
variable {K : Law} {α γ k : ℝ}

theorem actual_unit_box_iff {L : ℝ} {ν : FM} :
    ν ∈ Local18.box L ↔ ν ∈ lateBox L := by
  rw [AtomicAccess.box_eq]

/-- A common witness for the pointwise bound and, when the box is
nonempty, its infimum. On an empty box only the vacuous bound is used. -/
theorem actual_unit_many_witness (actual : actualLaw.{v} K α γ)
    (hk : k = powerIndex α γ)
    (access : ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K k b) :
    ∀ m : ℕ, 1 ≤ m → ∀ L : ℝ, 0 < L →
      ∃ d : ℝ, 0 < d ∧ (∀ ν ∈ lateBox L, d ≤ (K 1 ν).real (unitMany m)) ∧
        ((lateBox L).Nonempty → d ≤ sInf ((fun ν => (K 1 ν).real (unitMany m)) '' lateBox L)) := by
  subst k
  obtain ⟨B,_,hc,point⟩ := Local16.actual_scaled_sites actual
  obtain ⟨D,R,hD,hR,short⟩ := Theory03.power_short_interval actual
  have hk₀ : 0 < powerIndex α γ := lt_of_lt_of_le (by norm_num) (power_half actual)
  have hg := (Local18.actual_band_exponents actual).2
  intro m hm
  obtain ⟨x,l,u,ρ,η,b,O,sites,_,_,hb,_,_,mo,_,cost,_,markov,reach⟩ :=
    atomic_physical_access_budget actual rfl hk₀ hg hc (by norm_num : (0:ℝ) ≤ 2)
      hD.le (show 0 < R by linarith) access m hm
  let P := K (1-b).toNNReal
  let Q := K b.toNNReal
  have hQ : IsMarkovKernel Q := markov
  let z := fun (ξ : FM) (i : Fin m) =>
    2 * Real.exp (-Local18.bandRate B *
      (HeatStart.evolve ξ b (x i) / b ^ powerIndex α γ) ^ (1-γ))
  let w := fun (ξ : FM) (i : Fin m) =>
    ∑ j, D * b^(-(powerIndex α γ)-1/2) * gapPair ξ b (gapWindow (l i) (u i) R b j)
  obtain ⟨zeros,full⟩ := point b hb.1 m x O (fun ξ hξ => (cost ξ hξ).1)
  have gaps : ∀ ξ ∈ O, ∀ i, (Q ξ).real (Local18.openGapOccupied (l i) (u i)) ≤ w ξ i :=
    fun ξ _ i => gap_occupied_budget (Q := Q) hb.1 (sites.endpoints i) (short b hb.1 ξ)
  have budget : ∀ ξ ∈ O, ∑ i, (z ξ i + w ξ i) ≤ 1/2 :=
    fun ξ hξ => (cost ξ hξ).2.le
  intro L hL
  by_cases ne : (lateBox L).Nonempty
  · obtain ⟨prob,step,p,hp,arrive⟩ := reach L hL ne
    rw [AtomicAccess.box_eq] at prob step arrive ⊢
    exact ⟨p/2, Local18.many_pair_real_event sites L (K := K) (P := P) (Q := Q)
      mo (u := z) (v := w) prob step hp arrive zeros gaps budget full⟩
  exact ⟨1,zero_lt_one,fun ν hν => (ne ⟨ν,hν⟩).elim,fun h => (ne h).elim⟩

theorem actual_unit_many_lower (actual : actualLaw.{v} K α γ)
    (hk : k = powerIndex α γ) (access : ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K k b)
    (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ ν ∈ lateBox L, d ≤ (K 1 ν).real (unitMany m) := by
  obtain ⟨d,hd,h,_⟩ := actual_unit_many_witness actual hk access m hm L hL
  exact ⟨d,hd,h⟩

theorem actual_unit_many_sInf (actual : actualLaw.{v} K α γ)
    (hk : k = powerIndex α γ) (access : ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K k b)
    (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hL : 0 < L) (ne : (lateBox L).Nonempty) :
    0 < sInf ((fun ν => (K 1 ν).real (unitMany m)) '' lateBox L) := by
  obtain ⟨_,hd,_,h⟩ := actual_unit_many_witness actual hk access m hm L hL
  exact hd.trans_le (h ne)

/-- The boxes input of weak_spectral_strict_exponent. -/
theorem actual_unit_many_boxes (actual : actualLaw.{v} K α γ)
    (hk : k = powerIndex α γ) (access : ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K k b) :
    ∀ L : ℝ, 0 < L → (lateBox L).Nonempty → ∀ j : ℕ,
      0 < sInf ((fun ν => (K 1 ν).real (unitMany (j+1))) '' lateBox L) :=
  fun L hL ne j => actual_unit_many_sInf actual hk access (j+1) (Nat.succ_pos j) L hL ne

/-- One family for the two inputs hc and boxLower of weak_visit_lower
and actual_visit_lower. No common positive bound in j is asserted. -/
theorem actual_unit_many_visits (actual : actualLaw.{v} K α γ)
    (hk : k = powerIndex α γ) (access : ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K k b)
    (M : ℝ) (hm : 0 < M) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j) ∧
      ∀ j ν, ν ≠ 0 → ν ∈ lateBox M → c j ≤ (K 1 ν).real (unitMany (j+1)) := by
  choose c hc lower using fun j : ℕ =>
    actual_unit_many_lower actual hk access (j+1) (Nat.succ_pos j) M hm
  exact ⟨c,hc,fun j ν _ hν => lower j ν hν⟩

end Unified.Theory08
