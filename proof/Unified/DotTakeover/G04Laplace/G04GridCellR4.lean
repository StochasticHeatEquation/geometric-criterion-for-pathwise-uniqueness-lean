import Unified.DotTakeover.G04Laplace.G04CellActualR5
import Unified.DotTakeover.G04Laplace.G04SmoothJointR1
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 2000000
namespace G04.Dual.Grid
open Smooth Weights

def laplacePair (h : ℝ) (μ ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-pair h μ ν))

theorem laplacePair_meas : Measurable (fun z : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) =>
    laplacePair z.1 z.2.1 z.2.2) := pair_joint_meas.neg.exp.ennreal_ofReal

theorem laplacePair_le_one (h : ℝ) (μ ν : FiniteMeasure ℝ) : laplacePair h μ ν ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pair_nonneg _ _ _)))

theorem laplacePair_symm {h : ℝ} (hh : 0 < h) (μ ν : FiniteMeasure ℝ) :
    laplacePair h μ ν = laplacePair h ν μ := by simp [laplacePair,pair_symm hh μ ν]

variable {Ω : Type*} {E : Type} [MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set Ω} {A : Set E}

/-- Pure finite-product Fubini for two genuine conditional generator
equalities. Payment terms need not have a priori integrated moments. -/
theorem cell_product_balance (L M N : Ω × E → ℝ≥0∞)
    (hL : Measurable L) (hM : Measurable M) (hN : Measurable N)
    (Fpay : E → ℝ≥0∞) (Dpay : Ω → ℝ≥0∞)
    (hF : ∀ ζ, (∫⁻ ω in B, L (ω,ζ) ∂P) = (∫⁻ ω in B, M (ω,ζ) ∂P) + Fpay ζ)
    (hD : ∀ ω, (∫⁻ ζ in A, N (ω,ζ) ∂Q) = (∫⁻ ζ in A, M (ω,ζ) ∂Q) + Dpay ω) :
    (∫⁻ ζ in A, ∫⁻ ω in B, L (ω,ζ) ∂P ∂Q) + (∫⁻ ω in B, Dpay ω ∂P) =
      (∫⁻ ζ in A, ∫⁻ ω in B, N (ω,ζ) ∂P ∂Q) + (∫⁻ ζ in A, Fpay ζ ∂Q) := by
  have hf := lintegral_congr (μ:=Q.restrict A) hF
  have hd := lintegral_congr (μ:=P.restrict B) hD
  have hm1 : Measurable (fun ζ => ∫⁻ ω in B, M (ω,ζ) ∂P) := hM.lintegral_prod_left'
  have hm2 : Measurable (fun ω => ∫⁻ ζ in A, M (ω,ζ) ∂Q) := hM.lintegral_prod_right'
  rw [lintegral_add_left hm1] at hf
  have hNs := lintegral_lintegral_swap (μ:=P.restrict B) (ν:=Q.restrict A)
    (f:=fun ω ζ => N (ω,ζ)) hN.aemeasurable
  have hMs := lintegral_lintegral_swap (μ:=P.restrict B) (ν:=Q.restrict A)
    (f:=fun ω ζ => M (ω,ζ)) hM.aemeasurable
  rw [lintegral_add_left hm2,hNs,hMs] at hd
  rw [hf,hd]
  ac_rfl

variable {F : Filtration ℝ≥0 mE}
    [F.IsComplete Q] [F.IsRightContinuous] {V : Paths.Process E} {v : Paths.Field E}
    {η : E → WithTop ℝ≥0} {J : E → List Hit} {α γ ε L C : ℝ}
    {T s t : ℝ≥0} {W : Iterate.Family} {μ : Iterate.Space} {b : Branch} {f₀ : ℝ → ℝ}

/-- Exact dual cell payment for a fixed independent finite forward state.
Two half-lags combine to the single positive smoothing lag h. -/
def dualPayment (b : Branch) (ε α : ℝ) (V : Paths.Process E) (v : Paths.Field E)
    (σ : E → WithTop ℝ≥0) (T s t : ℝ≥0) (A : Set E) (h : ℝ) (hh : 0 < h)
    (ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ, occCell α v σ T
    (cellSymbol b ε V s t A ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh))) ζ ∂Q

theorem cellEndpoint_read_smooth (V : Paths.Process E) (σ : E → WithTop ℝ≥0)
    (T q t : ℝ≥0) (hqt : q ≤ t) (A : Set E) (hA : MeasurableSet A)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    (∫⁻ ζ,cellEndpoint V σ T q A ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh)) ζ ∂Q) =
      ∫⁻ ζ in A, laplacePair (h+(t:ℝ)-((min q (endTime T σ ζ):ℝ≥0):ℝ))
        ν (Lock.hold V σ T q ζ) ∂Q := by
  unfold cellEndpoint
  rw [lintegral_indicator hA]
  apply lintegral_congr
  intro ζ
  let k : ℝ≥0 := min q (endTime T σ ζ)
  let R : ℝ := (t:ℝ)+h/2
  have hk : (k:ℝ) ≤ (t:ℝ) := NNReal.coe_le_coe.mpr ((min_le_left q _).trans hqt)
  have hR : (k:ℝ) < R := by unfold R; linarith
  change ENNReal.ofReal (Real.exp (-ArcTest.weightedPair R (test ν (h/2) (half_pos hh))
    (Lock.hold V σ T q ζ) k)) = laplacePair (h+t-k) ν (Lock.hold V σ T q ζ)
  unfold laplacePair
  rw [weightedPair_test (Lock.hold V σ T q ζ) ν (half_pos hh) R k hR,
    show R-k+h/2 = h+t-k by unfold R; ring]
  rw [pair_symm (show 0 < h+(t:ℝ)-(k:ℝ) by linarith)]

theorem dual_smoothed_cell (D : Driving Q F b)
    (hw : GlobalLaw α (b.drift ε) W)
    (he : EvolutionOn Q F μ W α ε L C T V v η J b D)
    (ho : Outcome Q F f₀ μ V v η J α γ b ε L C T)
    (hst : s ≤ t) (htT : t ≤ T) (hA : MeasurableSet[F s] A)
    (hAlive : ∀ ζ ∈ A, (s:WithTop ℝ≥0) < first η T α v C ζ)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    let σ := first η T α v C
    (∫⁻ ζ in A, laplacePair (h+(t:ℝ)-((min t (endTime T σ ζ):ℝ≥0):ℝ))
      ν (Lock.hold V σ T t ζ) ∂Q) =
      (∫⁻ ζ in A, laplacePair (h+(t:ℝ)-s) ν (V s ζ) ∂Q) +
      dualPayment (Q:=Q) b ε α V v σ T s t A h hh ν := by
  intro σ
  have hA' : MeasurableSet A := F.le s _ hA
  have hR : (t:ℝ) < (t:ℝ)+h/2 := by linarith
  have hsE : ∀ ζ ∈ A, s ≤ endTime T σ ζ := by
    intro ζ hζ
    rw [← WithTop.coe_le_coe,coe_end,le_min_iff,WithTop.coe_le_coe]
    exact ⟨hst.trans htT,(hAlive ζ hζ).le⟩
  have hh0 := cellEndpoint_read_smooth (Q:=Q) V σ T t t le_rfl A hA' h hh ν
  have hh1 := cellEndpoint_read_smooth (Q:=Q) V σ T s t hst A hA' h hh ν
  have hh2 : (∫⁻ ζ,cellEndpoint V σ T s A ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh)) ζ ∂Q) =
      ∫⁻ ζ in A, laplacePair (h+(t:ℝ)-s) ν (V s ζ) ∂Q := by
    refine hh1.trans ?_
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA'] with ζ hz
    rw [min_eq_left (hsE ζ hz),Lock.live (hsE ζ hz)]
  calc
    _ = ∫⁻ ζ,cellEndpoint V σ T t A ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh)) ζ ∂Q := hh0.symm
    _ = (∫⁻ ζ,cellEndpoint V σ T s A ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh)) ζ ∂Q) +
        dualPayment (Q:=Q) b ε α V v σ T s t A h hh ν :=
      stopped_cell_expectation D hw he ho hst htT hA hAlive _ hR _ (test_nonneg ν (half_pos hh))
    _ = _ := congrArg (fun q => q + dualPayment (Q:=Q) b ε α V v σ T s t A h hh ν) hh2

end G04.Dual.Grid
#print axioms G04.Dual.Grid.cell_product_balance
#print axioms G04.Dual.Grid.dual_smoothed_cell
