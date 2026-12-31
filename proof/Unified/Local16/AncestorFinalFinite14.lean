import Unified.Local16.AncestorFiniteAssembly14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def ancestorObs (ρ : Measure E) (f : Reader E) (p : FM × FM) (t : ℝ≥0)
    (m y L k C₃ : ℝ) (i : ℕ) :=
  ∫ z in {z | gridU f p t y k i z ≤ C₃},
    (rootPi f p (t-(h i).toNNReal) (Metric.ball y (L*r i)) z).toReal ∂rootBias ρ f p t m

/-- Original finite-grid ancestors inequality. Each analytic premise
below is one of the original named bounds: coarse-test Δ/m, the
exterior-cost cutoff (already proved), weighted-high-count cutoff
(from the true conditional grid-tail proof), and short-laplace with its
explicit uniform additive error. All label geometry, ordinary and
biased path identification, normalization, and conditional accounting
are proved and applied here for the original ordered physical pair. -/
theorem ancestors_finite (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (hz : ReaderInitial ρ f) (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    {N : ℕ} {t : ℝ≥0} (hn : 6 ≤ N) (ht : h 3 < (t:ℝ)) (y k C₃ : ℝ)
    {L ζ M C c a : ℝ} (hL : 1 < L) (hζ : 0 < ζ) (hM : 0 < M)
    (hC : 0 < C) (hc : 0 < c) (hMass : (gap p).toMeasure.real univ = M)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (coarse : c ≤ (readerF ρ f (Metric.ball y (r N)) ζ t p.1 -
      readerF ρ f (Metric.ball y (r N)) ζ t p.2)/M)
    (hExt : Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)/ζ ≤ c/4)
    (hHigh : (∫ z in highEvent N C₃ (gridU f p t y k), payoff (Metric.ball y (r N)) ζ
      (readState f p.1 t z) ∂rootBias ρ f p t M) ≤ ζ*(c/4))
    (err : ℕ → ℝ) (hErr : ∀ n < N-2, 0 ≤ err n)
    (hShort : ∀ n < N-2, ShortInput ρ f (Metric.ball y (r N)) ζ
      (gridRem N t n) (C*(h (n+3))^(-a)) (err n))
    {α γ : ℝ} {b : SHEClosed.Conditional.Scheme α} {d : ClockRoot.Driver P F α}
    (hX : SchemePath d b γ p.2 X u) (hY : SchemePath d b γ p.1 Y v)
    (hadX : Adapted F X) (hadY : Adapted F Y) {record : Ω → E}
    (hrecord : MeasurePreserving record P ρ)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (record w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (record w) = Y t w)
    (hord : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) :
    (c/(10*C))*(N:ℝ) - (∑ i ∈ late N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
      ∑ i ∈ late N, (h i)^(-a) * ancestorObs ρ f p t M y L k C₃ i := by
  classical
  let w := gridCharge p N t y L ζ M init kit (N-2)
  let U := gridU f p t y k
  have hU (i : ℕ) : Measurable (U i) :=
    Unified.Laplace30.heatLevel_meas (readState_meas hf.measurable p.1 _) (hp i) k y
  have hwi (j : ℕ) (hj : j ∈ leafRange N) : Integrable (w j) ρ :=
    gridCharge_int hf.measurable p N t y L hζ hM init kit _ _
  have hw0 (j : ℕ) (hj : j ∈ leafRange N) : ∀ᵐ z ∂ρ, 0 ≤ w j z :=
    gridCharge_nonneg hf p ho N t y L hζ hM init kit _ _ (Finset.mem_range.mp hj)
  have htot : c ≤ ∫ z, totalWeight N w z ∂ρ := by
    rw [show (∫ z, totalWeight N w z ∂ρ) =
      (readerF ρ f (Metric.ball y (r N)) ζ t p.1-readerF ρ f (Metric.ball y (r N)) ζ t p.2)/M
      from gridCharge_total_integral hf.measurable p (by omega) y L hζ init kit]
    exact coarse
  have hext : (∫ z, exteriorWeight N w z ∂ρ) ≤ c/4 := by
    have hJ (j : ℕ) (hj : j ∈ outsideBadRange N) : j < 2^(N-2) := by
      have hj' : j ∈ (leafRange N).filter (outsideBad N) := hj
      exact Finset.mem_range.mp (Finset.mem_filter.mp hj').1
    have hb (j : ℕ) (hj : j ∈ outsideBadRange N) :
        (N:ℝ)/8 < Unified.AncestorWiener.outside (N-2) j := by
      have hj' : j ∈ (leafRange N).filter (outsideBad N) := hj
      exact (Finset.mem_filter.mp hj').2
    have hE := gridCharge_exterior hf hh hz p ho (by omega : 3 ≤ N) ht y hL hζ hM hMass init kit hJ hb
    change (∫ z, ∑ j ∈ outsideBadRange N, w j z ∂ρ) ≤ c/4
    rw [integral_finsetSum _ (fun j hj => hwi j (Finset.mem_range.mpr (hJ j hj)))]
    exact hE.trans hExt
  have hT : 0 < t := NNReal.coe_pos.mp ((hp 3).trans ht)
  have hhi : (∫ z in highEvent N C₃ U, totalWeight N w z ∂ρ) ≤ c/4 := by
    have h := gridCharge_marginal hf hh p ho (by omega : 3 ≤ N) hT y L hζ hM init kit
      (highEvent_meas N C₃ U hU)
    exact h.trans ((mul_le_mul_of_nonneg_left hHigh (by positivity)).trans_eq (by field_simp))
  have hcnt := integrated_good_count (P:=ρ) N hn C₃ U hU w hwi hw0
  have hs₀ : c*(N:ℝ)/10 ≤
    ∑ i ∈ late N, ∫ z in {z | U i z ≤ C₃}, insideWeight N i w z ∂ρ := by
    have hlo : c/2 ≤ (∫ z, totalWeight N w z ∂ρ) -
        (∫ z, exteriorWeight N w z ∂ρ) -
        (∫ z in highEvent N C₃ U, totalWeight N w z ∂ρ) := by linarith
    exact (show c*(N:ℝ)/10 = (N:ℝ)/5*(c/2) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hlo (by positivity)).trans hcnt)
  have hlate (i : ℕ) (hi : i ∈ late N) :
      (∫ z in {z | U i z ≤ C₃}, insideWeight N i w z ∂ρ) ≤
        C * ((h i)^(-a) * ancestorObs ρ f p t M y L k C₃ i) +
          (2^(i-3):ℝ)*(err (i-3)/M) := by
    have hi' := Finset.mem_Icc.mp hi
    let n := i-3
    have hii : 3 ≤ i := by omega
    have hn' : n < N-2 := by dsimp [n]; omega
    have en : n+3=i := by dsimp [n]; omega
    have eg := grid_inside_label_sum hf.measurable p y L ζ M init kit n hn'
    rw [en] at eg
    have e1 : (∫ z in {z | U i z ≤ C₃}, insideWeight N i w z ∂ρ) =
      ∫ z in {z | U i z ≤ C₃}, ∑ j ∈ Finset.range (2^n),
        gridCharge p N t y L ζ M init kit (n+1) (2*j) z ∂ρ :=
      integral_congr_ae (ae_restrict_of_ae eg)
    have hκ : 0 ≤ C*(h (n+3))^(-a) := mul_nonneg hC.le (Real.rpow_nonneg (hp _).le _)
    have h := grid_inside_sum_bias hf hh hz p ho (by omega : 3 ≤ N) ht y L k C₃ hζ hM init kit
      n hn' hκ (hErr n hn') (hShort n hn') hX hY hadX hadY hrecord hx hy hord
    rw [en] at h
    rw [e1]
    refine h.trans_eq ?_
    unfold ancestorObs
    simp only [Unified.AncestorWiener.region,en,mul_assoc]; rfl
  have hs₁ := hs₀.trans (Finset.sum_le_sum hlate)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs₁
  have h : (c*(N:ℝ)/10 - ∑ i ∈ late N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
      ∑ i ∈ late N, (h i)^(-a) * ancestorObs ρ f p t M y L k C₃ i :=
    (div_le_iff₀ hC).mpr (by linarith)
  convert h using 1 <;> ring

#print axioms ancestors_finite
end Unified.Local16.Ancestor14
