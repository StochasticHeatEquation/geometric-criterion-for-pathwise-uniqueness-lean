import L38WhiteWalsh
import OccupyWhite

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory13.DC30

namespace WhiteSite
open Theory05.Walsh
open Unified.Theory12 (sites SiteEquation zeroOutside siteSource site_pred site_local
  continuous_pred sigma0 seed tile tile_iff site_nonneg)

variable {Ω : Type*} {n : ℕ} {ξ γ : ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}

abbrev Idx (n : ℕ) := Fin (Fintype.card ↥(sites n))

def ix (n : ℕ) : Idx n ≃ ↥(sites n) := (Fintype.equivFin _).symm

theorem enum_sum (n : ℕ) (f : ℤ → ℝ) :
    (∑ j : Idx n, f (ix n j).val) = ∑ i ∈ sites n, f i :=
  ((ix n).sum_comp (fun i => f i.val)).trans (Finset.sum_attach (sites n) f)

def sources (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (j : Idx n) :=
  siteSource ξ γ X (ix n j)

def coeff (n : ℕ) (w : State) (j : Idx n) := (1/(n:ℝ)) * w (ix n j).val

def fieldW (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (w : State) :=
  mix (sources ξ γ X) (coeff n w)

def amp (l ξ γ : ℝ) (w x : State) (i : ℤ) :=
  l * w i * (Real.sqrt 2 / l * sigma0 ξ γ (x i))

def variance (D : Finset ℤ) (l ξ γ : ℝ) (w x : State) :=
  ∑ i ∈ D, l * (amp l ξ γ w x i)^2

def weightedJ (w : State) (J : ℝ≥0 → Ω → sites n → ℝ) (t : ℝ≥0) (ω : Ω) :=
  (1/(n:ℝ)) * ∑ i ∈ sites n, w i * zeroOutside (sites n) (J t ω) i

theorem fieldW_sum (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (w : State)
    (s : ℝ) (ω : Ω) (y : ℝ) :
    fieldW ξ γ X w s.toNNReal ω y =
      ∑ i ∈ sites n, (tile n i).indicator
        (fun _ => amp (1/n) ξ γ w (cells X s ω) i) y := by
  rw [← enum_sum]
  unfold fieldW mix
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : y ∈ tile n (ix n j).val
  · simp only [sources,siteSource,Set.indicator_of_mem h,coeff,amp,cells,zeroOutside,
      dite_eq_left (ix n j).property]
    ring
  · simp only [sources,siteSource,Set.indicator_of_notMem h,mul_zero]

/-- Half-open tiles force all cross terms to vanish, also at tile endpoints. -/
theorem tile_squares (hn : 0 < n) (a : ℤ → ℝ) (y : ℝ) :
    ‖(∑ i ∈ sites n, (tile n i).indicator (fun _ => a i) y)^2‖ₑ =
      ∑ i ∈ sites n, (tile n i).indicator (fun _ => ENNReal.ofReal ((a i)^2)) y := by
  by_cases hh : ∃ i ∈ sites n, y ∈ tile n i
  · obtain ⟨i,hi,hy⟩ := hh
    have off (j : ℤ) (hj : j ≠ i) : y ∉ tile n j := fun h =>
      hj (((tile_iff hn y j).mp h).symm.trans ((tile_iff hn y i).mp hy))
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by exact Set.indicator_of_notMem (off j hj) _),
      Finset.sum_eq_single_of_mem i hi (fun j _ hj => by exact Set.indicator_of_notMem (off j hj) _),
      Set.indicator_of_mem hy,Set.indicator_of_mem hy,Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (sq_nonneg _)]
  · have off (i : ℤ) (hi : i ∈ sites n) : y ∉ tile n i := fun h => hh ⟨i,hi,h⟩
    rw [Finset.sum_eq_zero (fun i hi => by exact Set.indicator_of_notMem (off i hi) _),
      Finset.sum_eq_zero (fun i hi => by exact Set.indicator_of_notMem (off i hi) _)]
    simp

theorem space_energy (hn : 0 < n) (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ)
    (w : State) (ω : Ω) (s : ℝ) :
    spatialEnergy (fieldW ξ γ X w) ω s =
      ENNReal.ofReal (variance (sites n) (1/n) ξ γ w (cells X s ω)) := by
  let a := amp (1/n) ξ γ w (cells X s ω)
  have hm (i : ℤ) : Measurable ((tile n i).indicator
      (fun _ : ℝ => ENNReal.ofReal ((a i)^2))) := measurable_const.indicator measurableSet_Ico
  unfold spatialEnergy variance
  simp_rw [fieldW_sum,tile_squares hn]
  rw [lintegral_finsetSum _ (fun i _ => hm i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tile,lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico,
    ← sub_div,add_sub_cancel_left,ENNReal.ofReal_mul (by positivity),mul_comm]

theorem cells_cont (hc : ∀ ω j, Continuous (fun t => X t ω j)) (ω : Ω) :
    Continuous (fun t => cells X t ω) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ sites n
  · simp only [cells,zeroOutside,dite_eq_left hi]
    exact (hc ω ⟨i,hi⟩).comp continuous_real_toNNReal
  · simp [cells,zeroOutside,hi,continuous_const]

theorem var_cont (D : Finset ℤ) (l ξ : ℝ) (hg : 0 ≤ γ) (w : State) :
    Continuous (variance D l ξ γ w) := by
  have ha (i : ℤ) : Continuous (fun x : State => amp l ξ γ w x i) := by
    unfold amp sigma0
    have hb : Continuous (fun x : State => max 0 (x i) + ξ) := by fun_prop
    exact continuous_const.mul (continuous_const.mul
      (((Real.continuous_rpow_const hg).comp hb).sub continuous_const))
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((ha i).pow 2)

theorem energy_eq (hn : 0 < n) (ξ : ℝ) (hg : 0 ≤ γ) (w : State)
    (hc : ∀ ω j, Continuous (fun t => X t ω j)) (ω : Ω) (t : ℝ≥0) :
    realEnergy (fieldW ξ γ X w) t ω =
      ∫ s in Ioc (0:ℝ) t, variance (sites n) (1/n) ξ γ w (cells X s ω) := by
  have hu := (var_cont (sites n) (1/n) ξ hg w).comp (cells_cont hc ω)
  have hp (s : ℝ) : 0 ≤ variance (sites n) (1/n) ξ γ w (cells X s ω) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hu.aestronglyMeasurable]
  unfold realEnergy pathEnergy
  simp_rw [space_energy hn]

end WhiteSite
end Unified.Theory13.DC30
