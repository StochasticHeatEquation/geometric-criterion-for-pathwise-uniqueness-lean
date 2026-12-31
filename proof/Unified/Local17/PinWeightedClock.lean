/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Clock.lean. -/
import Unified.Local17.PinWeightedStops
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

/-- Hilbert energy for the stopped weighted convolution. The spatial-time
output norm uses the quotient by the incoming backward weight. -/
def emission (a j x : ℝ) (u : Slice) (n : ℕ) :=
  ∫⁻ p in active a j x u n,
    l2 (fun q => ENNReal.ofReal (quotient x p.1 p.2 q)) ^ a * cost a j x u p ∂unitBox

theorem emission_le {a : ℝ} (ha : 0 < a) (j x : ℝ) (u : Slice) (n : ℕ) :
    emission a j x u n ≤ bridgeC ^ a * stopped a j x u n := by
  unfold stopped clock
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le bridgeC_finite)]
  apply lintegral_mono_ae
  have hh : ∀ᵐ p ∂unitBox, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ae_restrict_of_ae hh] with p hp
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (quotient_l2 hp.1.le hp.2 x p.2) ha.le) _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Slice} {μ : FiniteMeasure ℝ} {a j p x : ℝ} {K : ℝ≥0∞}

/-- The two stochastic inputs are local agreement on pre-stop output
times and the Hilbert noise estimate for the full stopped convolution.
Z is its absolute value on the full output strip. -/
def LocalMild (P : Measure Ω) (U : Ω → Slice) (μ : FiniteMeasure ℝ)
    (a j p x : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∃ Z : Ω → ℝ × ℝ → ℝ≥0∞, (∀ᵐ ω ∂P, Measurable (Z ω)) ∧
    (∀ᵐ ω ∂P, ∀ᵐ r ∂unitBox.restrict (active a j x (U ω) n),
      ENNReal.ofReal (w x r) * (U ω r : ℝ≥0∞) ≤ initial μ x r + Z ω r) ∧
    (∫⁻ ω, l2 (Z ω)^(j*p) ∂P) ≤ K * ∫⁻ ω, emission a j x (U ω) n ^ (j*p/a) ∂P

def boundC (a j p : ℝ) (K : ℝ≥0∞) := constant a j p (K * bridgeC^(j*p))

theorem boundC_finite (a j p : ℝ) (K : ℝ≥0∞) : boundC a j p K ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem weighted_clock (ha : a ≤ 2) (hj : 0 < j) (hja : j < a)
    (hp : 1 ≤ p) (hjp : 1 ≤ j*p) (hk : K ≠ ⊤)
    (hu : Measurable (Function.uncurry U))
    (hi : ∀ᵐ ω ∂P, (∫⁻ r, (U ω r : ℝ≥0∞)^j ∂unitBox) ≠ ⊤)
    (mild : LocalMild P U μ a j p x K) :
    (∫⁻ ω, clock a j x (U ω) univ ^ p ∂P) ≤
      boundC a j p K * (1 + ENNReal.ofReal (HeatStart.evolve μ 1 x)^(j*p)) := by
  have ha0 := hj.trans hja
  have hp0 := zero_lt_one.trans_le hp
  have hpow : 0 < j*p/a := by positivity
  have hm (n : ℕ) := measurable_stopped a j x hu n
  have he : (fun ω => clock a j x (U ω) univ ^ p) =ᵐ[P]
      (fun ω => ⨆ n, stopped a j x (U ω) n ^ p) := by
    filter_upwards [hi] with ω h
    rw [← stopped_limit (local_finite ha0 x h), ENNReal.iSup_rpow_of_nonneg hp0.le]
  rw [lintegral_congr_ae he,lintegral_iSup (fun n => (hm n).pow_const p)
    (fun i k h ω => ENNReal.rpow_le_rpow (stopped_mono a j x (U ω) h) hp0.le)]
  apply iSup_le
  intro n
  obtain ⟨Z,hz,hpath,hnoise⟩ := mild n
  have hfin : (∫⁻ ω, stopped a j x (U ω) n ^ p ∂P) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
    have hn : (∫⁻ _ : Ω, (n:ℝ≥0∞) ^ p ∂P) = (n:ℝ≥0∞) ^ p := by simp
    rw [← hn]
    exact lintegral_mono fun ω => ENNReal.rpow_le_rpow (stopped_le _ _ _ _ _) hp0.le
  have hf := ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hjp) bridgeC_finite
  apply stopped_moment ha hj hja hp hjp ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hk hf)
    (hm n) (Z:=fun ω => l2 (Z ω)) hfin
  · filter_upwards [hz,hpath] with ω h₁ h₂
    exact stopped_bound ha hj hja μ _ h₁ h₂
  · apply hnoise.trans
    rw [mul_assoc, ← lintegral_const_mul' _ _ hf]
    apply mul_le_mul_right
    apply lintegral_mono
    intro ω
    apply (ENNReal.rpow_le_rpow (emission_le ha0 j x (U ω) n) hpow.le).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpow.le, ← ENNReal.rpow_mul,show a*(j*p/a)=j*p by field_simp]

theorem stable_weighted {γ : ℝ} (ha : 1 < a) (ha' : a < 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1) (hk : K ≠ ⊤)
    (hu : Measurable (Function.uncurry U))
    (hi : ∀ᵐ ω ∂P, (∫⁻ r, (U ω r : ℝ≥0∞)^(a*γ) ∂unitBox) ≠ ⊤)
    (mild : LocalMild P U μ a (a*γ) 1 x K) :
    (∫⁻ ω, clock a (a*γ) x (U ω) univ ∂P) ≤
      boundC a (a*γ) 1 K * (1 + ENNReal.ofReal (HeatStart.evolve μ 1 x)^(a*γ)) := by
  have h := zero_lt_one.trans ha
  have hj : 1 ≤ a*γ := (div_le_iff₀' h).mp hg
  simpa only [ENNReal.rpow_one,mul_one] using weighted_clock ha'.le (zero_lt_one.trans_le hj)
    (by simpa using mul_lt_mul_of_pos_left hg' h) le_rfl (by rwa [mul_one]) hk hu hi mild

theorem gaussian_weighted {γ q : ℝ} (hg : 1/2 ≤ γ) (hg' : γ < 1) (hq : 2 ≤ q)
    (hk : K ≠ ⊤) (hu : Measurable (Function.uncurry U))
    (hi : ∀ᵐ ω ∂P, (∫⁻ r, (U ω r : ℝ≥0∞)^(2*γ) ∂unitBox) ≠ ⊤)
    (mild : LocalMild P U μ 2 (2*γ) (q/2) x K) :
    (∫⁻ ω, clock 2 (2*γ) x (U ω) univ ^ (q/2) ∂P) ≤
      boundC 2 (2*γ) (q/2) K * (1 + ENNReal.ofReal (HeatStart.evolve μ 1 x)^(γ*q)) := by
  have hj : 1 ≤ 2*γ := by linarith
  have hp : 1 ≤ q/2 := by linarith
  simpa only [show 2*γ*(q/2) = γ*q by ring] using weighted_clock le_rfl
    (zero_lt_one.trans_le hj) (by linarith : 2*γ < 2) hp (one_le_mul_of_one_le_of_one_le hj hp)
    hk hu hi mild
end G17Closed.Weighted
