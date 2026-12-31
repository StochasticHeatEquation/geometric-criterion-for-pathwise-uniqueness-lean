import Unified.DotTakeover.G04Laplace.G04SymbolMeanR3
import Unified.DotTakeover.G04Laplace.G04ReflectedJumpR1
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth ArcTest

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω}
    {V : Paths.Process E} {v : Paths.Field E} {σ : E → WithTop ℝ≥0}
    {R T : ℝ≥0} {B : Set Ω} {α ε h q K : ℝ} {b : Branch}

def fixedDualRead (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω) (V : Paths.Process E)
    (R : ℝ≥0) (b : Branch) (ε h : ℝ) (ζ : E) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in B, laplacePair h (Function.leftLim (fun s => V s ζ) p.1.toNNReal) (X ((R:ℝ)-p.1).toNNReal ω) *
    ENNReal.ofReal (b.symbol ε (HeatStart.evolve (X ((R:ℝ)-p.1).toNNReal ω) h p.2)) ∂P

theorem mesh_right_lag_le {s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (n : ℕ) :
    h+(meshRight T s n:ℝ)-s ≤ h+(T:ℝ)/(n+1) := by
  have hleft := NNReal.coe_lt_coe.mpr (meshIndex_cell hT hs n).2.1
  have he := mesh_step T n (meshIndex T n s)
  unfold meshRight
  linarith

theorem mesh_forward_time_mem {s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (n : ℕ) :
    R-meshRight T s n ∈ Icc (R-T) R :=
  ⟨tsub_le_tsub_left (meshRight_le hT hs n) R,tsub_le_self⟩

theorem gridDualRead_physical {ζ : E} (hc : IsCadlag (fun s => V s ζ))
    (hT : 0 < T) (hh : 0 < h) (p : ℝ × ℝ) (hp : p.1 ∈ Ioc (0:ℝ) (T:ℝ)) (n : ℕ) :
    gridDualRead P B X V R T b ε h n ζ p =
      ∫⁻ ω in B, laplacePair (h+(meshRight T p.1.toNNReal n:ℝ)-p.1)
        (Function.leftLim (fun s => V s ζ) p.1.toNNReal) (X (R-meshRight T p.1.toNNReal n) ω) *
        ENNReal.ofReal (b.symbol ε (HeatStart.evolve (X (R-meshRight T p.1.toNNReal n) ω)
          (h+(meshRight T p.1.toNNReal n:ℝ)-p.1) p.2)) ∂P := by
  have hs : p.1.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hp.1,
    Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  have hcoe := Real.coe_toNNReal _ hp.1.le
  have hcell := meshIndex_cell hT hs n
  have hslab : p ∈ slab (mesh T n (meshIndex T n p.1.toNNReal))
      (meshRight T p.1.toNNReal n) := by
    refine ⟨⟨?_,?_⟩,mem_univ _⟩
    · simpa only [hcoe] using NNReal.coe_lt_coe.mpr hcell.2.1
    · simpa only [hcoe,meshRight] using NNReal.coe_le_coe.mpr hcell.2.2
  unfold gridDualRead meshRight
  apply lintegral_congr
  intro ω
  exact dualRead_eq hc _ b ε h hh _ _ ω p hslab

theorem physical_symbol_mean_bound (he : 0 < ε) (hj : 0 ≤ b.index)
    (hq : b.index < q) (hq2 : q ≤ 2) (hK : 0 ≤ K)
    (M : FiniteMeasure ℝ) (ν : Ω → FiniteMeasure ℝ) (hν : Measurable ν) (δ x : ℝ)
    (hmom : (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (ν ω) δ x)^q ∂P) ≤ ENNReal.ofReal K) :
    (∫⁻ ω in B, laplacePair δ M (ν ω)*ENNReal.ofReal (b.symbol ε (HeatStart.evolve (ν ω) δ x)) ∂P) ≤
      ENNReal.ofReal (1+K) := by
  let Z (ω : Ω) := HeatStart.evolve (ν ω) δ x
  have hZ : Measurable Z := Absorption.joint_heat.comp (hν.prodMk (measurable_const.prodMk measurable_const))
  have hb : (∫⁻ ω, ENNReal.ofReal (Z ω^q) ∂P) ≤ ENNReal.ofReal K := by
    simpa only [Z,← ENNReal.ofReal_rpow_of_nonneg (HeatStart.nonneg _ _ _) (hj.trans hq.le)] using hmom
  calc
    _ = ∫⁻ ω in B, ENNReal.ofReal (symbolPay b ε δ M (ν ω) x) ∂P := by
      apply lintegral_congr
      intro ω
      rw [symbolPay,laplacePair,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (symbolPay b ε δ M (ν ω) x) ∂P := setLIntegral_le_lintegral _ _
    _ ≤ _ := payoff_lintegral_bound hj hq hK (fun ω => HeatStart.nonneg _ _ _) hZ
      (fun ω => symbolPay_le he hq hq2 δ M (ν ω) x) hb

theorem gridDual_point_limit (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    {ζ : E} (hc : IsCadlag (fun s => V s ζ)) (hT : 0 < T) (hTR : T < R)
    (hh : 0 < h) (hh1 : h < 1) (he : 0 < ε) (hj : 0 ≤ b.index)
    (hq : b.index < q) (hq2 : q ≤ 2) (hK : 0 ≤ K) (hB : MeasurableSet B)
    (hmom : ∀ t : ℝ≥0, t ∈ Icc (R-T) R → ∀ δ : ℝ, δ ∈ Ioc (0:ℝ) 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X t ω) δ x)^q ∂P) ≤ ENNReal.ofReal K)
    (p : ℝ × ℝ) (hp : p.1 ∈ Ioc (0:ℝ) (T:ℝ))
    (hcont : ∀ᵐ ω ∂P, Function.leftLim (fun t => X t ω) ((R:ℝ)-p.1).toNNReal = X ((R:ℝ)-p.1).toNNReal ω) :
    Tendsto (fun n => gridDualRead P B X V R T b ε h n ζ p) atTop
      (𝓝 (fixedDualRead P B X V R b ε h ζ p)) := by
  let s := p.1.toNNReal
  have hs : s ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  have hcoe : (s:ℝ) = p.1 := Real.coe_toNNReal _ hp.1.le
  have htime : ((R:ℝ)-p.1).toNNReal = R-s := by
    rw [← hcoe,← NNReal.coe_sub (hs.2.trans hTR.le),Real.toNNReal_coe]
  let d (n : ℕ) := h+(meshRight T s n:ℝ)-p.1
  have hd : Tendsto d atTop (𝓝 h) := by simpa only [d,hcoe] using mesh_right_lag hT hs h
  have hdpos (n : ℕ) : 0 < d n := by
    have hright := NNReal.coe_le_coe.mpr (meshIndex_cell hT hs n).2.2
    change (s:ℝ) ≤ (meshRight T s n:ℝ) at hright
    unfold d
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hh1))
  let M := Function.leftLim (fun s => V s ζ) s
  have hν (n : ℕ) : Measurable (X (R-meshRight T s (n+N))) := (hX _).mono (F.le _) le_rfl
  have hν0 : Measurable (X (R-s)) := (hX _).mono (F.le _) le_rfl
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X (R-meshRight T s (n+N)) ω) atTop (𝓝 (X (R-s) ω)) := by
    filter_upwards [hcX,hcont] with ω hw hc'
    rw [htime] at hc'
    exact (tendsto_add_atTop_iff_nat N).mpr (mesh_reflected_state hT hs hTR.le hw hc')
  have ht := symbolPay_mean_tendsto he hj hq hq2 hK hB M p.2
    (fun n => X (R-meshRight T s (n+N))) (X (R-s)) hν hν0
    (fun n => d (n+N)) h hh ((tendsto_add_atTop_iff_nat N).mpr hd) hlim
    (fun n => hmom _ (mesh_forward_time_mem hT hs _) _ ⟨hdpos _,(hN _ (Nat.le_add_left _ _)).le⟩ _)
    (hmom _ ⟨tsub_le_tsub_left hs.2 R,tsub_le_self⟩ _ ⟨hh,hh1.le⟩ _)
  rw [← tendsto_add_atTop_iff_nat N]
  simp_rw [gridDualRead_physical hc hT hh p hp]
  simpa only [fixedDualRead,htime,M,s,d] using ht

end G04.Dual.Grid
#print axioms G04.Dual.Grid.mesh_right_lag_le
#print axioms G04.Dual.Grid.mesh_forward_time_mem
#print axioms G04.Dual.Grid.gridDualRead_physical
#print axioms G04.Dual.Grid.physical_symbol_mean_bound
#print axioms G04.Dual.Grid.gridDual_point_limit
