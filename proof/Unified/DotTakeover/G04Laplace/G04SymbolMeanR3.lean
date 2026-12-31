import Unified.DotTakeover.G04Laplace.G04UIPayoffR2
import Unified.DotTakeover.G04Laplace.G04GridLimitsR5
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth Weights

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Set Ω} {b : Branch} {ε q K : ℝ}

def symbolPay (b : Branch) (ε δ : ℝ) (M ν : FiniteMeasure ℝ) (x : ℝ) : ℝ :=
    Real.exp (-pair δ M ν) * b.symbol ε (HeatStart.evolve ν δ x)

theorem symbolPay_nonneg (b : Branch) (ε δ : ℝ) (M ν : FiniteMeasure ℝ) (x : ℝ) :
    0 ≤ symbolPay b ε δ M ν x :=
  mul_nonneg (Real.exp_nonneg _) (symbol_nonneg b ε (HeatStart.nonneg _ _ _))

theorem symbolPay_le (he : 0 < ε) (hq : b.index < q) (hq2 : q ≤ 2)
    (δ : ℝ) (M ν : FiniteMeasure ℝ) (x : ℝ) :
    symbolPay b ε δ M ν x ≤ (HeatStart.evolve ν δ x)^b.index := by
  unfold symbolPay
  have hSym := symbol_nonneg b ε (HeatStart.nonneg ν δ x)
  exact (mul_le_of_le_one_left hSym
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pair_nonneg _ _ _)))).trans
    (sub_nonneg.mp (b.gap he hq hq2 (HeatStart.nonneg _ _ _)).1)

theorem symbolPay_meas (he : 0 < ε) (δ : ℝ) (M : FiniteMeasure ℝ)
    (ν : Ω → FiniteMeasure ℝ) (hν : Measurable ν) (x : ℝ) :
    Measurable (fun ω => symbolPay b ε δ M (ν ω) x) := by
  have hp : Measurable (fun ω => pair δ M (ν ω)) :=
    pair_joint_meas.comp (measurable_const.prodMk (measurable_const.prodMk hν))
  have hh : Measurable (fun ω => HeatStart.evolve (ν ω) δ x) :=
    Absorption.joint_heat.comp (hν.prodMk (measurable_const.prodMk measurable_const))
  have hs := (symbol_clipped_meas b he).comp hh
  unfold symbolPay
  apply hp.neg.exp.mul
  convert hs using 1
  funext ω
  rw [Function.comp_apply,max_eq_left (HeatStart.nonneg _ _ _)]

theorem symbolPay_tendsto {ν : ℕ → FiniteMeasure ℝ} {ν₀ : FiniteMeasure ℝ}
    {δ : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hδ : Tendsto δ atTop (𝓝 h)) (hν : Tendsto ν atTop (𝓝 ν₀))
    (he : 0 < ε) (M : FiniteMeasure ℝ) (x : ℝ) :
    Tendsto (fun n => symbolPay b ε (δ n) M (ν n) x) atTop (𝓝 (symbolPay b ε h M ν₀ x)) := by
  have hp := pair_tendsto hh hδ (tendsto_const_nhds (x:=M)) hν
  have hheat := evolve_tendsto hh hδ hν x
  have hs := (symbol_clipped_cont b he).continuousAt.tendsto.comp hheat
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hp.neg
  have h := hexp.mul hs
  simpa only [symbolPay,Function.comp_apply,max_eq_left (HeatStart.nonneg _ _ _)] using h

/-- Physical dual cell integrals converge in mean from the true forward
weak-state convergence and deterministic-time q-moment. No pathwise mass
supremum, stronger dual hypothesis, or dual generator identity is assumed. -/
theorem symbolPay_mean_tendsto (he : 0 < ε) (hj : 0 ≤ b.index)
    (hq : b.index < q) (hq2 : q ≤ 2) (hK : 0 ≤ K) (hB : MeasurableSet B)
    (M : FiniteMeasure ℝ) (x : ℝ) (ν : ℕ → Ω → FiniteMeasure ℝ) (ν₀ : Ω → FiniteMeasure ℝ)
    (hν : ∀ n, Measurable (ν n)) (hν₀ : Measurable ν₀)
    (δ : ℕ → ℝ) (h : ℝ) (hh : 0 < h) (hδ : Tendsto δ atTop (𝓝 h))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ν n ω) atTop (𝓝 (ν₀ ω)))
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (ν n ω) (δ n) x)^q ∂P) ≤ ENNReal.ofReal K)
    (hbound₀ : (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (ν₀ ω) h x)^q ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => ∫⁻ ω in B, laplacePair (δ n) M (ν n ω) *
      ENNReal.ofReal (b.symbol ε (HeatStart.evolve (ν n ω) (δ n) x)) ∂P) atTop
      (𝓝 (∫⁻ ω in B, laplacePair h M (ν₀ ω) *
        ENNReal.ofReal (b.symbol ε (HeatStart.evolve (ν₀ ω) h x)) ∂P)) := by
  let f (n : ℕ) := B.indicator (fun ω => symbolPay b ε (δ n) M (ν n ω) x)
  let g := B.indicator (fun ω => symbolPay b ε h M (ν₀ ω) x)
  let Z (n : ℕ) (ω : Ω) := HeatStart.evolve (ν n ω) (δ n) x
  let Y (ω : Ω) := HeatStart.evolve (ν₀ ω) h x
  have hf (n : ℕ) : Measurable (f n) := (symbolPay_meas he (δ n) M (ν n) (hν n) x).indicator hB
  have hg : Measurable g := (symbolPay_meas he h M ν₀ hν₀ x).indicator hB
  have hZ (n : ℕ) : Measurable (Z n) := Absorption.joint_heat.comp ((hν n).prodMk (measurable_const.prodMk measurable_const))
  have hY : Measurable Y := Absorption.joint_heat.comp (hν₀.prodMk (measurable_const.prodMk measurable_const))
  have hn (n : ℕ) (ω : Ω) : 0 ≤ f n ω := indicator_nonneg (fun ω _ => symbolPay_nonneg b ε (δ n) M (ν n ω) x) _
  have hgn (ω : Ω) : 0 ≤ g ω := indicator_nonneg (fun ω _ => symbolPay_nonneg b ε h M (ν₀ ω) x) _
  have hle (n : ℕ) (ω : Ω) : f n ω ≤ Z n ω^b.index := by
    by_cases hw : ω ∈ B
    · simp only [f,indicator_of_mem hw]
      exact symbolPay_le he hq hq2 _ _ _ _
    · simp only [f,indicator_of_notMem hw]
      exact Real.rpow_nonneg (HeatStart.nonneg _ _ _) _
  have hle' (ω : Ω) : g ω ≤ Y ω^b.index := by
    by_cases hw : ω ∈ B
    · simp only [g,indicator_of_mem hw]
      exact symbolPay_le he hq hq2 _ _ _ _
    · simp only [g,indicator_of_notMem hw]
      exact Real.rpow_nonneg (HeatStart.nonneg _ _ _) _
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hlim] with ω hw
    by_cases hmem : ω ∈ B
    · simp only [f,g,indicator_of_mem hmem]
      exact symbolPay_tendsto hh hδ hw he M x
    · simp only [f,g,indicator_of_notMem hmem]
      exact tendsto_const_nhds
  have hq0 : 0 ≤ q := hj.trans hq.le
  have hb (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Z n ω ^ q) ∂P) ≤ ENNReal.ofReal K := by
    simp only [Z,← ENNReal.ofReal_rpow_of_nonneg (HeatStart.nonneg _ _ _) hq0]; exact hbound n
  have hb₀ : (∫⁻ ω, ENNReal.ofReal (Y ω ^ q) ∂P) ≤ ENNReal.ofReal K := by
    simp only [Y,← ENNReal.ofReal_rpow_of_nonneg (HeatStart.nonneg _ _ _) hq0]; exact hbound₀
  have ht := payoff_lintegral_tendsto hj hq hK hf hg hZ hY hn hgn
    (fun _ _ => HeatStart.nonneg _ _ _) (fun _ => HeatStart.nonneg _ _ _) hle hle' hb hb₀ hlim'
  have hread (δ' : ℝ) (ν' : Ω → FiniteMeasure ℝ) :
      (∫⁻ ω, ENNReal.ofReal (B.indicator (fun ω => symbolPay b ε δ' M (ν' ω) x) ω) ∂P) =
      ∫⁻ ω in B, laplacePair δ' M (ν' ω) * ENNReal.ofReal (b.symbol ε (HeatStart.evolve (ν' ω) δ' x)) ∂P := by
    rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro ω
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw,indicator_of_mem hw,symbolPay,laplacePair,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · rw [indicator_of_notMem hw,indicator_of_notMem hw,ENNReal.ofReal_zero]
  simpa only [f,g,hread] using ht

end G04.Dual.Grid
#print axioms G04.Dual.Grid.symbolPay_nonneg
#print axioms G04.Dual.Grid.symbolPay_le
#print axioms G04.Dual.Grid.symbolPay_meas
#print axioms G04.Dual.Grid.symbolPay_tendsto
#print axioms G04.Dual.Grid.symbolPay_mean_tendsto
