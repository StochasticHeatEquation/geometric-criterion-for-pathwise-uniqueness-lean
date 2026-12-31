import DotFutureCells

/-! A common diagonal of signed clipped reads, then the original Walsh
integrals, on the original space. No independence of the integrand from
the future driver is imposed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotIntegrals.Future
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {C : Set Ω} {p : Ω → Ω}
open SHEClosed.Actual.Limit hiding window
open DotIntegrals.Recorded
variable {U : Ω → Plane → ℝ} {K N m' : ℕ}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F}

theorem ae_tends {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : ∀ n : ℕ, P {ω | 1/((n:ℝ)+1) < |g ω - f n ω|} ≤ (1/2:ℝ≥0∞)^n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  let A := fun n : ℕ => {ω | 1/((n:ℝ)+1) < |g ω - f n ω|}
  have ht : ∑' n, P (A n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum
      (f:=fun n=>P (A n)) (g:=fun n => (1/2:ℝ≥0∞)^n) h)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (by norm_num)
  filter_upwards [ae_eventually_notMem ht] with ω hw
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hw] with n hn
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact le_of_not_gt hn

theorem scalar_pull (R : Restriction P F r T C p) (noise : SameWhite W r T C p)
    {V : Ω → Plane → ℝ}
    (hu : Measurable (fun p : Ω × Plane => U p.1 p.2))
    (hp : PredictableField F (sample U)) (hl : LocallySquareIntegrable P (sample U))
    (hs : ∀ ω, restrictPlane r T (U ω) = U ω)
    (hv : Measurable (fun p : Ω × Plane => V p.1 p.2))
    (hp' : PredictableField F (sample V)) (hl' : LocallySquareIntegrable P (sample V))
    (hs' : ∀ ω, restrictPlane r T (V ω) = V ω)
    (he : ∀ ω, ω ∈ C → V ω = U (p ω)) (hz : ∀ ω, ω ∉ C → V ω = 0) :
    ∀ᵐ ω ∂P, Real.sqrt 2 * localIntegral W hp' hl' T ω =
      C.indicator ((fun x => Real.sqrt 2 * localIntegral W hp hl T x) ∘ p) ω := by
  obtain ⟨N,hN⟩ := exists_nat_ge T
  let I := fun ω => Real.sqrt 2 * localIntegral W hp hl T ω
  let J := fun ω => Real.sqrt 2 * localIntegral W hp' hl' T ω
  have together (n : ℕ) : ∃ K j : ℕ,
      P {ω | 1/((n:ℝ)+1) < |I ω - finiteRead W r T N K j U ω|} ≤ (1/2:ℝ≥0∞)^n ∧
      P {ω | 1/((n:ℝ)+1) < |J ω - finiteRead W r T N K j V ω|} ≤ (1/2:ℝ≥0∞)^n := by
    have heps : 0 < 1/((n:ℝ)+1) := by positivity
    have heta : 0 < (1/2:ℝ≥0∞)^n :=
      pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))
    obtain ⟨K,h1,h2⟩ := ((finiteRead_error W hN hu hp hl hs heps heta).and
      (finiteRead_error W hN hv hp' hl' hs' heps heta)).exists
    exact ⟨K,(h1.and h2).exists⟩
  choose K j hk hj using together
  have ha := ae_tends (g:=I) (f:=fun n => finiteRead W r T N (K n) (j n) U) hk
  have hb := ae_tends (g:=J) (f:=fun n => finiteRead W r T N (K n) (j n) V) hj
  filter_upwards [R.pull_ae ha,hb,ae_all_iff.mpr (fun n => read_pull noise N (K n) (j n) he hz)]
    with ω h1 h2 hw
  by_cases hc : ω ∈ C
  · rw [indicator_of_mem hc,Function.comp_apply]
    refine tendsto_nhds_unique h2 ((h1 hc).congr' (Eventually.of_forall fun n => ?_))
    simpa only [indicator_of_mem hc,Function.comp_apply] using (hw n).symm
  · rw [indicator_of_notMem hc]
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    simpa only [indicator_of_notMem hc] using (hw n).symm

def planeField (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (z : Plane) :=
  window r T H z.1.toNNReal ω z.2

theorem sample_plane (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    sample (planeField r T H) = window r T H := by
  funext s ω y
  simp [sample,planeField]

theorem supported_plane (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    restrictPlane r T (planeField r T H ω) = planeField r T H ω := by
  funext z
  by_cases h : z ∈ Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ)
  · exact indicator_of_mem h _
  rw [restrictPlane,indicator_of_notMem h]
  have hn : z.1.toNNReal ∉ Ioc r T := by
    simpa only [mem_preimage,mem_Ioc,Real.lt_toNNReal_iff_coe_lt,
      Real.toNNReal_le_iff_le_coe] using h
  simp [planeField,window,hn]

theorem scalar_window (R : Restriction P F r T C p) (noise : SameWhite W r T C p)
    {A B : ℝ≥0 → Ω → ℝ → ℝ}
    (ha : PredictableField F (window r T A)) (la : LocallySquareIntegrable P (window r T A))
    (hb : PredictableField F (window r T B)) (lb : LocallySquareIntegrable P (window r T B))
    (he : ∀ ω, ω ∈ C → planeField r T B ω = planeField r T A (p ω))
    (hz : ∀ ω, ω ∉ C → planeField r T B ω = 0) :
    ∀ᵐ ω ∂P, Real.sqrt 2 * localIntegral W hb lb T ω =
      C.indicator ((fun x => Real.sqrt 2 * localIntegral W ha la T x) ∘ p) ω := by
  have hpa : PredictableField F (sample (planeField r T A)) := by rw [sample_plane]; exact ha
  have hla : LocallySquareIntegrable P (sample (planeField r T A)) := by rw [sample_plane]; exact la
  have hpb : PredictableField F (sample (planeField r T B)) := by rw [sample_plane]; exact hb
  have hlb : LocallySquareIntegrable P (sample (planeField r T B)) := by rw [sample_plane]; exact lb
  have hm := scalar_pull R noise (Pred.meas (H:=window r T A) ha) hpa hla
    (supported_plane r T A) (Pred.meas (H:=window r T B) hb) hpb hlb (supported_plane r T B) he hz
  simpa only [sample_plane] using hm

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E}

theorem walsh_pull (R : Restriction P F r T C p) (noise : SameWhite W r T C p)
    {M L : ℝ≥0 → Ω → E} {h : Pred F H} {hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞}
    {k : Pred F (pulled r T C p H)}
    {kf : ∀ᵐ ω ∂P, clock 2 r T (pulled r T C p H) ω ≠ ∞}
    (hM : Walsh W b h hf M) (hL : Walsh W b k kf L) :
    ∀ᵐ ω ∂P, L T ω = C.indicator (M T ∘ p) ω := by
  have hi (i : ι) : ∀ᵐ ω ∂P, gaussCoord W b k kf i T ω =
      C.indicator (gaussCoord W b h hf i T ∘ p) ω := by
    refine scalar_window R noise (A:=component b H i) (B:=component b (pulled r T C p H) i)
      ((component_pred b h i).timeWindow r T) (gaussCoord_local b hf i)
      ((component_pred b k i).timeWindow r T) (gaussCoord_local b kf i) ?_ ?_
    · intro ω hc
      funext z
      by_cases hs : z.1.toNNReal ∈ Ioc r T <;>
        simp [planeField,window,component,pulled,mask,hc,hs]
    · intro ω hc
      funext z
      simp [planeField,window,component,pulled,mask,hc]
  filter_upwards [R.pull_ae hM.2.2,hL.2.2,ae_all_iff.mpr hi] with ω hm hl hw
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hl,hw]
  by_cases hc : ω ∈ C
  · simp only [indicator_of_mem hc,Function.comp_apply,hm hc]
  · simp [hc]

theorem restricted_future_white (R : Restriction P F r T C p)
    (noise : SameWhite W r T C p) (b : HilbertBasis ι ℝ E) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞) :
    Pred F (pulled r T C p H) ∧
    (∀ᵐ ω ∂P, clock 2 r T (pulled r T C p H) ω ≠ ∞) ∧
    ∃ M L, Walsh W b h hf M ∧
      Walsh W b (R.pred h) (R.finite (by norm_num : (0:ℝ) < 2) hf) L ∧
      ∀ᵐ ω ∂P, L T ω = C.indicator (M T ∘ p) ω := by
  have hp := R.pred h
  have hu := R.finite (by norm_num : (0:ℝ) < 2) hf
  obtain ⟨M,hM⟩ := walsh_exists b W h hf
  obtain ⟨L,hL⟩ := walsh_exists b W hp hu
  exact ⟨hp,hu,M,L,hM,hL,walsh_pull R noise hM hL⟩

end DotIntegrals.Future
end
