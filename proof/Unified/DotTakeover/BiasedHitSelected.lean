import Unified.DotTakeover.BiasedHitPair
import Unified.DotTakeover.JointSamplingReaders

/-! Read L49 from the common B106 and first-sampling choice.
    Every estimate uses the original pair, including its mass and driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.JointSampling
open Unified.Local16.Window05 (massPower)
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel ordinary_realized_kernel)
open SHEG14.FirstHit SHEG14.FirstHit.BallGrid
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe w
set_option maxHeartbeats 2000000
variable {α γ C ζ τ x R q e : ℝ} {N : ℕ} {v : Fin N → ℝ≥0} {T : ℝ≥0}

/-- The sampling terminal lies in the likelihood interval even for
    t below the first mesh point, where subtraction in ℝ≥0 truncates. -/
theorem hit_terminal_le_two (g : PaperGrid) (hD : 4 ≤ g.D0) (ht : g.t ≤ 2) :
    g.T ≤ 2 := by
  apply le_trans _ (samplingTerminal_le_time 2 g.i (by exact_mod_cast (show (5:ℝ)/4 ≤ 2 by norm_num)) hD)
  unfold PaperGrid.T PaperGrid.q PaperGrid.s1 sampleTerminal samplingS1
  exact add_le_add_left (add_le_add_left (add_le_add_left (tsub_le_tsub_right ht _) _) _) _

theorem hit_ball_eq (x R q : ℝ) : outerBall x R q = ball34 x R q := by
  unfold outerBall ball34
  congr 1
  ring

/-- The literal test in the joint choice uses ζ = η², the open outer ball,
    and the same power of the sampling unit. -/
theorem hit_test_eq (g : PaperGrid) (x R : ℝ) :
    laplaceFunction (outerBall x R g.q) (g.η^2) = Hit27.test x R g.q g.bStar := by
  rw [hit_ball_eq]
  rfl

/-- Before the eventual threshold, the payoff difference is at most
    the lower-start Laplace value. This gives a finite prefix bound. -/
private theorem hit_prefix (K : Laplace30.Terminal) (f : ℝ → ℝ) (t : ℝ≥0)
    (a : ℝ) (hC : 0 ≤ C) : Hit27.ShortError K f t a C 1 := by
  intro μ ν
  have hn := Laplace30.value_nn K f μ
  have hm := Laplace30.mass_nonneg ν
  have h₁ : (1:ℝ) ≤ C * (t:ℝ)^(-a) * Laplace30.mass ν + 1 := by
    exact le_add_of_nonneg_left (by positivity)
  exact (sub_le_self _ (Laplace30.value_nn K f (μ+ν))).trans (le_mul_of_one_le_right hn h₁)

/-- The finite bound retains the exact error
    exp(1) ζ e/m. This holds for every family of adapted events. -/
theorem paper_hit_bound (adm : RootAux.Admissible α γ) (p : ManyLog.Pair.{w} α γ)
    (g : PaperGrid) (hD : 4 ≤ g.D0) (ht : g.t ≤ 2) (hC : 0 ≤ C) (he : 0 ≤ e)
    (x R : ℝ)
    (hs : ∀ j : Fin (g.J (massPower α γ)),
      Hit27.ShortError (ordinaryRealizedKernel adm p.input p.coef (g.T-g.v (massPower α γ) j))
        (Hit27.test x R g.q g.bStar) ((g.T-g.v (massPower α γ) j:ℝ≥0):ℝ)
        (massPower α γ) C e) :
    HitBound p (g.v (massPower α γ)) g.T (outerBall x R g.q) (g.η^2) g.τ C
      (Real.exp 1*g.η^2*(e/p.m)) := by
  have hq : 0 < g.q := samplingUnit_pos g.i hD
  have hη : 0 < g.η := samplingEta_pos hq _
  have hτ : 0 < (g.τ:ℝ) := samplingTau_pos hq
  have hr := actual_sampling_grid_range hq g.bStar (massPower α γ) g.s1
  apply pair_hit_bound adm p (sampleGrid_mono _ _ _ _) (fun j => (hr j).2.1)
    (hit_terminal_le_two g hD ht) (pow_pos hη 2) hτ hC he (fun j => (hr j).2.2)
    Metric.isOpen_ball.measurableSet
  rw [← hit_test_eq g x R] at hs
  exact hs

/-- The deterministic remainder works simultaneously for all observation
    origins, bounded centers and adapted events for each fixed mesh i. -/
def SelectedHitRate (adm : RootAux.Admissible α γ) (p : ℕ → ManyLog.Pair.{w} α γ)
    (D0 : ℝ≥0) (b R : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun n => e n/(p n).m) atTop (𝓝 0) ∧
    ∀ i : ℕ, ∃ rem : ℕ → ℝ, (∀ n, 0 ≤ rem n) ∧ Tendsto rem atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, LiteralGridRate.{w} adm (p n).coef D0 b R C (e n) i ∧
        rem n = Real.exp 1*(samplingEta (samplingUnit i D0) b)^2*(e n/(p n).m)) ∧
      ∀ n, ∀ t : ℝ≥0, t ≤ 2 → ∀ x : ℝ, |x| ≤ 2 →
        let g := PaperGrid.mk t i D0 b
        HitBound (p n) (g.v (massPower α γ)) g.T (outerBall x R g.q) (g.η^2) g.τ C (rem n)

/-- Consume a sequence already chosen by B106. No fresh selection is made. -/
theorem selected_biased_hit_low_mass (adm : RootAux.Admissible α γ)
    (p : ℕ → ManyLog.Pair.{w} α γ) {D0 : ℝ≥0} (hD : 4 ≤ D0) {b R : ℝ}
    (h : SelectedShortRate adm p D0 b R) :
    SelectedHitRate adm p D0 b R := by
  obtain ⟨C,hC,e,he,he0,hed,hr⟩ := h
  refine ⟨C,hC,e,he,he0,hed,?_⟩
  intro i
  obtain ⟨n₀,hgood⟩ := eventually_atTop.1 (hr i)
  let z := (samplingEta (samplingUnit i D0) b)^2
  let err : ℕ → ℝ := fun n => if n₀ ≤ n then e n else 1
  have hnn (n : ℕ) : 0 ≤ err n := by
    dsimp only [err]
    split
    · exact he n
    · exact zero_le_one
  have hd : Tendsto (fun n => err n/(p n).m) atTop (𝓝 0) := by
    apply hed.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [err,ite_eq_left hn]
  refine ⟨fun n => Real.exp 1*z*(err n/(p n).m),?_,low_error_vanish hd z,?_,?_⟩
  · intro n
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (div_nonneg (hnn n) (p n).m_pos.le)
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact ⟨hgood n hn,by simp only [err,z,ite_eq_left hn]⟩
  intro n t ht x hx g
  have hC₀ := zero_le_one.trans hC
  apply paper_hit_bound adm (p n) g hD ht hC₀ (hnn n) x R
  intro j
  by_cases hn : n₀ ≤ n
  · rw [show err n = e n by simp [err,hn]]
    exact ((pair_grid_rate adm (p n) D0 (hgood n hn)).2 t x hx j).shortError
  · rw [show err n = 1 by simp [err,hn]]
    exact hit_prefix _ _ _ _ hC₀

/-- Each of the manuscript's concrete threshold gates is adapted. -/
theorem pair_paper_events (adm : RootAux.Admissible α γ) (p : ManyLog.Pair.{w} α γ)
    (g : PaperGrid) (hD : 4 ≤ g.D0) (x R H₀ c₀ C₀ C₁ A : ℝ) :
    ∀ j, MeasurableSet[p.F (g.v (massPower α γ) j)]
      (g.H α γ p.X p.Y x R H₀ c₀ C₀ C₁ A j) := by
  have ho := ManyLog.Ordinary.strong_order p.coef adm p.upper p.lower
  have hq : 0 < g.q := samplingUnit_pos g.i hD
  have hr := actual_sampling_grid_range hq g.bStar (massPower α γ) g.s1
  exact sampleH_meas (Strong.path_equation p.upper).2.1.adapted
    (Strong.path_equation p.lower).2.1.adapted ho
    (fun j => (le_add_of_nonneg_right (show 0 ≤ g.q from bot_le)).trans (hr j).1)

/-- The low-mass input in the oscillation estimate, using the actual H,
    time-2 law and normalized gap on the very same path. -/
theorem pair_paper_low (adm : RootAux.Admissible α γ) (p : ManyLog.Pair.{w} α γ)
    (g : PaperGrid) (hD : 4 ≤ g.D0) (x R H₀ c₀ C₀ C₁ A rem : ℝ)
    (h : HitBound p (g.v (massPower α γ)) g.T (outerBall x R g.q) (g.η^2) g.τ C rem) :
    let H := g.H α γ p.X p.Y x R H₀ c₀ C₀ C₁ A
    let J := outerBall x R g.q
    (∫⁻ ω in hit H ∩ low p.X g.T J (g.η^2),
        normalized p.X p.Y g.T (testOne J) ω ∂p.Q) ≤
      ENNReal.ofReal ((Real.exp 1*C)*g.η^2*(g.τ:ℝ)^(-massPower α γ))*p.Q (hit H) +
        ENNReal.ofReal rem :=
  (h _ (pair_paper_events adm p g hD x R H₀ c₀ C₀ C₁ A)).2

/-- Identify the normalized gap in L49 with the sampling pair's own
    open-interval profile. This includes a zero denominator. -/
theorem pair_piBall (adm : RootAux.Admissible α γ) (p : ManyLog.Pair.{w} α γ)
    (T : ℝ≥0) (x r : ℝ) :
    ∀ᵐ ω ∂p.Q, (gapProbability p.X p.Y T ω).real (Metric.ball x r) = p.piBall T x r ω := by
  have hac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  filter_upwards [(p.order_all adm).filter_mono hac.ae_le,
    (p.nonneg adm).filter_mono hac.ae_le] with ω ho hd
  have hm : 0 ≤ p.M T ω := by
    rw [← p.mass_eq]
    exact mul_nonneg p.m_pos.le (hd T)
  have ht : (gapState p.X p.Y T ω : Measure ℝ) univ = ENNReal.ofReal (p.M T ω) :=
    gap_total _ _ (ho T)
  simp only [gapProbability,Measure.real,smul_apply,smul_eq_mul,ht,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hm,Real.ball_eq_Ioo,
    ManyLog.Pair.piBall,ManyLog.ball,ManyLog.Ordinary.gap,Real.toNNReal_coe,div_eq_mul_inv]
  exact mul_comm _ _

theorem HitBound.piBall (adm : RootAux.Admissible α γ)
    {p : ManyLog.Pair.{w} α γ} {r rem : ℝ}
    (h : HitBound p v T (Metric.ball x r) ζ τ C rem)
    {H : Fin N → Set p.Ω} (hH : ∀ j, MeasurableSet[p.F (v j)] (H j)) :
    (∫ ω, (⋃ j, H j).indicator (fun _ => (1:ℝ)) ω * p.piBall T x r ω *
      {z | ManyLog.ball (p.X T z) x r ≤ ζ}.indicator (fun _ => (1:ℝ)) ω ∂p.Q) ≤
      (Real.exp 1*C)*ζ*τ^(-massPower α γ)*p.Q.real (⋃ j, H j) + rem := by
  refine Eq.trans_le ?_ (h H hH).1
  apply integral_congr_ae
  filter_upwards [pair_piBall adm p T x r] with ω hw
  rw [hw,Real.ball_eq_Ioo]
  rfl

open Unified.VisitPair Unified.VisitPair.FirstSampling
open Unified.ManyLog (Data Sampling LogGain cap)
open G23.Sampling

/-- Keep the complete first-sampling output and both original indicator
    rates while adding L49. The only sequence is the one previously chosen
    by first_and_short_from_failure. -/
theorem first_and_short_with_biased_hit {H : ℝ} (d : Data α γ)
    (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
      ∀ D0 : ℝ≥0, 4 ≤ D0 → ∀ b R : ℝ, 0 < b → 8 ≤ R →
      ∀ extra : ℕ → List Profile.{w+1}, ¬LogGain.{w} α γ d.C d.G →
      ∃ p : ℕ → ManyLog.Pair.{w} α γ,
        Sampling d p cap ∧ ManyLog.MaxSmall p ∧
        (∀ i, ManyLog.Small p (extra i)) ∧
        (∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (_root_.Unified.ManyLog.unitTime D0 i)
          H C₂ c C (rate n*(p n).m)) ∧
        (∀ i, FirstRate p (_root_.Unified.ManyLog.unitTime D0 i) H C₂ c C) ∧
        (∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, ∀ i ∈ I, c * ancestor (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime D0 i) H C₂ - r n ≤
            Unified.VisitPair.FirstSampling.observed (p n) (ManyLog.h i)
              (_root_.Unified.ManyLog.unitTime D0 i) H (c/2) C) ∧
        SelectedShortRate d.admissible p D0 b R ∧ SelectedHitRate d.admissible p D0 b R := by
  obtain ⟨c,C,hc,hC,win,h⟩ := first_and_short_from_failure.{w} d hH C₂
  refine ⟨c,C,hc,hC,win,?_⟩
  intro D0 hD b R hb hR extra fail
  obtain ⟨p,samp,tail,other,first,rates,obs,short⟩ := h D0 hD b R hb hR extra fail
  exact ⟨p,samp,tail,other,first,rates,obs,short,
    selected_biased_hit_low_mass d.admissible p hD short⟩

end Unified.DotTakeover.JointSampling
#print axioms Unified.DotTakeover.JointSampling.hit_terminal_le_two
#print axioms Unified.DotTakeover.JointSampling.hit_ball_eq
#print axioms Unified.DotTakeover.JointSampling.hit_test_eq
#print axioms Unified.DotTakeover.JointSampling.paper_hit_bound
#print axioms Unified.DotTakeover.JointSampling.SelectedHitRate
#print axioms Unified.DotTakeover.JointSampling.selected_biased_hit_low_mass
#print axioms Unified.DotTakeover.JointSampling.pair_paper_events
#print axioms Unified.DotTakeover.JointSampling.pair_paper_low
#print axioms Unified.DotTakeover.JointSampling.first_and_short_with_biased_hit
#print axioms Unified.DotTakeover.JointSampling.pair_piBall
#print axioms Unified.DotTakeover.JointSampling.HitBound.piBall
