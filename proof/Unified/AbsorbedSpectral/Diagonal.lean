import Unified.AbsorbedSpectral.Assemble
import Unified.AbsorbedSpectral.Error

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
open SHEUnified.K3
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ : ℝ} {r : ℝ≥0} {f : AbsorptionSign.Test}
  (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x)

theorem Ready.terminal_meas (p : Ready.{v} i γ r) (δ : ℝ≥0) (j : Fin 2) :
    Measurable (p.terminal δ j) := by
  unfold Ready.terminal
  apply Measurable.comp (focus_meas _ _ _)
  cases i with
  | none => exact (PairDriver.white_spec p.w j).paths.adapted.measurable
  | some a => exact (PairDriver.jump_spec p.w j).paths.adapted.measurable

theorem Ready.likelihood_event_bound (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ)
    {d : p.w.Ω → ℝ} {e ε : ℝ} (md : Measurable d) (pd : ∀ ω, 0 ≤ d ω)
    (id : Integrable d p.w.P) (he : (∫ ω, d ω ∂p.w.P) ≤ e) (hε : 0 < ε) :
    (p.law sf hf δ hd).real {ω | ε < d ω} ≤
      Real.sqrt (likelihoodCap sf hf i δ hd * e / ε) := by
  obtain ⟨hL,mL,iL,i2,hm,hc⟩ := p.likelihood_spec sf hf δ hd
  have mL' : Measurable (p.likelihood sf hf δ hd) := mL.mono (p.w.F.le _) le_rfl
  have hp : MemLp (p.likelihood sf hf δ hd) 2 p.w.P :=
    (memLp_two_iff_integrable_sq mL'.aestronglyMeasurable).mpr i2
  have cap : (∫ a, (p.likelihood sf hf δ hd a)^2 ∂p.w.P) ≤ likelihoodCap sf hf i δ hd := by
    rw [← integral_condExp (p.w.F.le r)]
    exact (integral_mono_ae integrable_condExp (integrable_const _) hc).trans_eq (by simp)
  exact likelihood_discrepancy mL' hL hp cap md pd id he hε

variable {p : ℕ → Ready.{v} i γ r} {x : ∀ n, (p n).w.Ω → Slice}
variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
variable {Φ : FM → ℝ} {b e : ℕ → ℝ}

def rowError (p : ℕ → Ready.{v} i γ r) (Φ : FM → ℝ) (b : ℕ → ℝ)
    (δ : ℕ → ℝ≥0) (n j : ℕ) (a : (p n).w.Ω) :=
  |Φ ((p n).terminal (δ j) 0 a)-b n*Φ ((p n).terminal (δ j) 1 a)|

def rowCap (i : Option Stable.Index) (δ : ℕ → ℝ≥0) (hd : ∀ n, 0 < δ n) (e : ℕ → ℝ)
    (n j : ℕ) :=
  Real.sqrt (likelihoodCap sf hf i (δ j) (hd j) * e n / (1/((j:ℝ)+1)))

theorem rowCap_tendsto (δ : ℕ → ℝ≥0) (hd : ∀ n, 0 < δ n)
    (he : Tendsto e atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => rowCap sf hf i δ hd e n j) atTop (𝓝 0) := by
  unfold rowCap
  simpa only [Function.comp_def,mul_zero,zero_div,Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp
    ((he.const_mul (likelihoodCap sf hf i (δ j) (hd j))).div_const (1/((j:ℝ)+1))))

theorem diagonal_spectral (δ : ℕ → ℝ≥0) (hd : ∀ n, 0 < δ n)
    (hδ : Tendsto (fun n => (δ n:ℝ)) atTop (𝓝 0))
    (mΦ : Measurable Φ)
    (hint : ∀ n j, Integrable (rowError p Φ b δ n j) (p n).w.P)
    (hbound : ∀ n j, (∫ a, rowError p Φ b δ n j a ∂(p n).w.P) ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧
      Tendsto (fun n => (δ (J n):ℝ)) atTop (𝓝[>] (0:ℝ)) ∧
      ∀ ε : ℝ, 0 < ε →
        vanishes (sequenceLaw sf hf (p:=p) (δ:=fun n => δ (J n)) (fun n => hd (J n)))
          (errorBad Φ (fun n => (p n).terminal (δ (J n)) 0)
            (fun n => (p n).terminal (δ (J n)) 1) b ε) := by
  obtain ⟨J,_,hJ,hh⟩ := block_error (fun j => rowCap_tendsto (i:=i) sf hf δ hd he j)
  refine ⟨J,hJ,tendsto_nhdsWithin_iff.mpr ⟨hδ.comp hJ,Eventually.of_forall
    (fun n => NNReal.coe_pos.mpr (hd (J n)))⟩,?_⟩
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.2
  intro τ hτ
  obtain ⟨q,hq,hq'⟩ := small_real τ hτ
  have h0 : Tendsto (fun n => (1:ℝ)/((J n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hJ
  filter_upwards [hh,h0.eventually (gt_mem_nhds (show 0 < min ε q from lt_min hε hq.1))] with n hn hsmall
  let z := J n
  let D := (p n).law sf hf (δ z) (hd z)
  haveI : IsProbabilityMeasure D := (p n).probability sf hf (δ z) (hd z)
  have hm0 : Measurable (fun a => Φ ((p n).terminal (δ z) 0 a)-b n*Φ ((p n).terminal (δ z) 1 a)) :=
    (mΦ.comp ((p n).terminal_meas (δ z) 0)).sub
      (measurable_const.mul (mΦ.comp ((p n).terminal_meas (δ z) 1)))
  have hmeas : Measurable (rowError p Φ b δ n z) := continuous_abs.measurable.comp hm0
  have hb := (p n).likelihood_event_bound sf hf (δ z) (hd z) hmeas
    (fun _ => abs_nonneg _) (hint n z) (hbound n z)
    (by positivity : 0 < 1/((z:ℝ)+1))
  have hB : D.real (errorBad Φ (fun n => (p n).terminal (δ (J n)) 0)
      (fun n => (p n).terminal (δ (J n)) 1) b ε n) ≤ 1/((z:ℝ)+1) := by
    have hs : errorBad Φ (fun n => (p n).terminal (δ (J n)) 0)
        (fun n => (p n).terminal (δ (J n)) 1) b ε n ⊆
        {a | 1/((z:ℝ)+1) < rowError p Φ b δ n z a} := by
      intro a ha
      exact (hsmall.trans_le (min_le_left _ _)).trans ha
    exact (measureReal_mono hs).trans (hb.trans hn)
  have hhq : D (errorBad Φ (fun n => (p n).terminal (δ (J n)) 0)
      (fun n => (p n).terminal (δ (J n)) 1) b ε n) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top D _)]
    exact ENNReal.ofReal_le_ofReal (hB.trans (hsmall.trans_le (min_le_right _ _)).le)
  exact hhq.trans hq'.le

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.Ready.likelihood_event_bound
#print axioms Unified.AbsorbedSpectral.diagonal_spectral
