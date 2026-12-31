import Unified.DotTakeover.G04Laplace.G04GridDualLimitR3
import Unified.DotTakeover.G04Laplace.G04SmoothedMomentR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} [F.IsComplete P] [F.IsRightContinuous]
    [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {V : Paths.Process E} {v : Paths.Field E} {η : E → WithTop ℝ≥0} {J : E → List Hit}
    {R T r : ℝ≥0} {B : Set Ω} {α γ ε h q L C : ℝ} {b : Branch} {f₀ : ℝ → ℝ}
    {μ : Iterate.Space}

theorem branch_index_one_le (b : Branch) : 1 ≤ b.index := by
  cases b with
  | linear => exact le_rfl
  | stable a => exact a.property.1.le

theorem actual_dual_fixedLag_from_moment (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (ho : Outcome Q G f₀ μ V v η J α γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hh : 0 < h) (hh1 : h < 1)
    (hq : b.index < q) (hqα : q < α) (hB : MeasurableSet[F r] B) {K : ℝ} (hK : 0 ≤ K)
    (hmom : ∀ t : ℝ≥0, t ∈ Icc (R-T) R → ∀ δ : ℝ, δ ∈ Ioc (0:ℝ) 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X t ω) δ x)^q ∂P) ≤ ENNReal.ofReal K) :
    let σ := first η T α v C
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b α ε h i) atTop
      (𝓝 (∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ α v σ T ζ ∂Q)) := by
  intro σ
  have hs := ho.raw.stopped
  have hf (ζ : E) : IsFiniteMeasure (occ α v σ T ζ) :=
    ⟨(first_cap (zero_lt_one.trans ho.raw.alpha.1).le ζ).trans_lt ENNReal.ofReal_lt_top⟩
  have ht := gridDual_fixedLag_read_limit hX hcX hs.adapted hs.paths hs.predictable hs.stopping hf
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top hs.cap hT hTR hh hh1 hs.eps.1
    (zero_le_one.trans (branch_index_one_le b)) hq (hqα.le.trans ho.raw.alpha.2)
    hK (F.le r _ hB) hmom
  have he (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b α ε h i) =
        ∫⁻ ζ, ∫⁻ p, gridDualRead P B X V R T b ε h n ζ p ∂occ α v σ T ζ ∂Q :=
    gridDual_sum_read hX hs.adapted hs.paths hs.predictable hs.stopping hf hs.eps.1 hh hT n
  simpa only [he] using ht

theorem actual_stable_dual_fixedLag {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u)
    (ho : Outcome Q G f₀ μ V v η J a.val γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hh : 0 < h) (hh1 : h < 1)
    (hq : b.index < q) (hqα : q < a.val) (hB : MeasurableSet[F r] B) :
    let σ := first η T a.val v C
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b a.val ε h i) atTop
      (𝓝 (∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ a.val v σ T ζ ∂Q)) := by
  intro σ
  have hR : 0 < (R:ℝ) := NNReal.coe_pos.mpr (hT.trans hTR)
  obtain ⟨K,hK,hm⟩ := SHEClosed.Actual.stable_smoothed_window_mass hx hR
    ((branch_index_one_le b).trans hq.le) hqα
  let a₀ := ((R-T:ℝ≥0):ℝ)
  have ha₀ : 0 < a₀ := NNReal.coe_pos.mpr (tsub_pos_of_lt hTR)
  let K' := K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)
  have hK' : 0 ≤ K' := by unfold K'; positivity
  apply actual_dual_fixedLag_from_moment hx.paths.adapted hx.paths.cadlag ho hT hTR hh hh1 hq hqα hB hK'
  intro s hs δ hd x
  have hsr : (s:ℝ) ∈ Icc a₀ (R:ℝ) := ⟨NNReal.coe_le_coe.mpr hs.1,NNReal.coe_le_coe.mpr hs.2⟩
  simpa only [Real.toNNReal_coe] using hm a₀ ha₀ (s:ℝ) hsr δ hd.1 hd.2 x

theorem actual_gaussian_dual_fixedLag {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u)
    (ho : Outcome Q G f₀ μ V v η J 2 γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hh : 0 < h) (hh1 : h < 1)
    (hq : b.index < q) (hqα : q < 2) (hB : MeasurableSet[F r] B) :
    let σ := first η T 2 v C
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b 2 ε h i) atTop
      (𝓝 (∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ 2 v σ T ζ ∂Q)) := by
  intro σ
  have hR : 0 < (R:ℝ) := NNReal.coe_pos.mpr (hT.trans hTR)
  obtain ⟨K,hK,hm⟩ := SHEClosed.Actual.gaussian_smoothed_window_mass hx hR
    ((branch_index_one_le b).trans hq.le)
  let a₀ := ((R-T:ℝ≥0):ℝ)
  have ha₀ : 0 < a₀ := NNReal.coe_pos.mpr (tsub_pos_of_lt hTR)
  let K' := K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)
  have hK' : 0 ≤ K' := by unfold K'; positivity
  apply actual_dual_fixedLag_from_moment hx.paths.adapted hx.paths.cadlag ho hT hTR hh hh1 hq hqα hB hK'
  intro s hs δ hd x
  have hsr : (s:ℝ) ∈ Icc a₀ (R:ℝ) := ⟨NNReal.coe_le_coe.mpr hs.1,NNReal.coe_le_coe.mpr hs.2⟩
  simpa only [Real.toNNReal_coe] using hm a₀ ha₀ (s:ℝ) hsr δ hd.1 hd.2 x

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actual_dual_fixedLag_from_moment
#print axioms G04.Dual.Grid.actual_stable_dual_fixedLag
#print axioms G04.Dual.Grid.actual_gaussian_dual_fixedLag
