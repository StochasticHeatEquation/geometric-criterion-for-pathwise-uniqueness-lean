import Unified.DotTakeover.EarlyWindowStrictSpectrum
import Unified.DotTakeover.ManyLogWindowsUpper

/-! Identify the corrected sampling starts and the full early event with
those of the chosen physical pair. No selection takes place here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.EarlyWindow.ActualPair
open Unified.ManyLog (Data Windows Pair Sampling)
open Unified.DotTakeover.ManyLogProjection (driver_white driver_marked)
universe u v
set_option maxHeartbeats 1900000
variable {α γ : ℝ}

/-- The original unit measure in the actual initial increment. -/
def startProb (p : Pair.{u} α γ) : ProbabilityMeasure ℝ :=
  ⟨p.π₀.toMeasure, ⟨by rw [← FiniteMeasure.ennreal_mass,p.π_prob]; simp⟩⟩

theorem upper_eq (p : Pair.{u} α γ) :
    upper p.base p.m (startProb p) = p.base + p.inc := by
  rw [p.inc_eq]
  rfl

/-- The bracket from the corrected statement, evaluated on the given
processes. All times, measures and the open ball are kept explicit. -/
def earlyIntegral (p : Pair.{u} α γ) (H c C D : ℝ) (i : ℕ) : ℝ :=
  let k := SHEClosed.Joint.scaling α γ
  let h := ((2:ℝ)^i)⁻¹
  let u := h / D
  let E := fun t x : ℝ => {ω |
    HeatStart.evolve (p.Y (t-h+u).toNNReal ω) (H*u) x ≤ C*u^k ∧
    c*u^(k+1/2) ≤ (p.Y (t-h+u).toNNReal ω).toMeasure.real (Metric.ball x (Real.sqrt u))}
  ∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
    ∫ ω, (E t x).indicator (fun _ => (1:ℝ)) ω ∂p.Q

theorem earlyIntegral_eq (w : Windows) (p : Pair.{u} α γ) (i : ℕ) :
    earlyIntegral p w.H w.c₀ w.C₀ w.D i =
      Windows.bracket p (fun t x => (w.E p i t x).indicator (fun _ => (1:ℝ))) := by
  unfold earlyIntegral
  simp only [Real.ball_eq_Ioo]
  rfl

/-- One error for the whole fixed window family. Only the eventual
threshold in n can depend on D and i. -/
def UniformEarly (d : Data α γ) (H c C M : ℝ) : Prop :=
  ∀ (p : ℕ → Pair.{u} α γ) (K : ℕ → ℝ), Sampling d p K →
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ D : ℝ, 1 ≤ D → ∀ i : ℕ, 2 ≤ i → ∀ᶠ n in atTop,
      earlyIntegral (p n) H c C D i ≤ M*(1+d.G)*(ManyLog.unitTime D i)^d.σ + e n

/-- The actual event E of the original windows under the same Q. -/
def EarlyBound (d : Data α γ) (w : Windows) (p : ℕ → Pair.{u} α γ) (M : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ i : ℕ, 2 ≤ i → ∀ᶠ n in atTop,
      Windows.bracket (p n) (fun t x => (w.E (p n) i t x).indicator (fun _ => (1:ℝ))) ≤
        M*(1+d.G)*(w.u i)^d.σ + e n

theorem UniformEarly.specialize {d : Data α γ} {M : ℝ} {w : Windows}
    (h : UniformEarly.{u} d w.H w.c₀ w.C₀ M) (p : ℕ → Pair.{u} α γ) {K : ℕ → ℝ}
    (sample : Sampling d p K) : EarlyBound d w p M := by
  obtain ⟨e,he,hlim,all⟩ := h p K sample
  refine ⟨e,he,hlim,?_⟩
  intro i hi
  filter_upwards [all w.D (by linarith [w.D_large,w.H_large]) i hi] with n hn
  rw [← earlyIntegral_eq]
  exact hn

theorem same_pair_early (d : Data α γ)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ → ℝ} {Gp : Measure ℝ → ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp)
    {H c C : ℝ} (hH : 1 ≤ H) (hc : 0 < c) (hC : 0 < C) :
    ∃ M : ℝ, 0 ≤ M ∧ UniformEarly.{u} d H c C M := by
  by_cases h : α = 2
  · subst α
    obtain ⟨M,hM,bound⟩ := white_early_from_paper_witness.{u,v} d.admissible wp
      d.sigma_pos d.sigma_lt d.sigma_k hH hc hC
    refine ⟨M,hM,?_⟩
    intro p K sample
    let spaces : ∀ n, MeasurableSpace (p n).Ω := fun n => (p n).space
    let probs : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
    let comps : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
    let rights : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
    choose D hD using fun n => driver_white (p n).input rfl
    refine bound (Ω := fun n => (p n).Ω) (P := fun n => (p n).P) (F := fun n => (p n).F)
      (X := fun n => (p n).X) (Y := fun n => (p n).Y)
      (v := fun n => (p n).x) (w := fun n => (p n).y)
      (ν := fun n => (p n).base) (π₀ := fun n => startProb (p n))
      (B := fun n => (p n).coef) (d := fun n => (p n).m) (K := K) (W := D)
      sample.offset ?_ ?_ (fun n => (p n).m_pos) sample.diverges d.G d.G_pos sample.low
    · intro n
      rw [← hD n, upper_eq]
      exact (p n).upper
    · intro n
      rw [← hD n]
      exact (p n).lower
  · let δ : Stable.Index := ⟨α,d.admissible.lower,lt_of_le_of_ne d.admissible.upper h⟩
    obtain ⟨M,hM,bound⟩ := marked_early_from_paper_witness.{u,v} δ d.admissible wp
      d.sigma_pos d.sigma_lt d.sigma_k hH hc hC
    refine ⟨M,hM,?_⟩
    intro p K sample
    let spaces : ∀ n, MeasurableSpace (p n).Ω := fun n => (p n).space
    let probs : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
    let comps : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
    let rights : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
    choose D hD using fun n => driver_marked (p n).input δ rfl
    refine bound (Ω := fun n => (p n).Ω) (P := fun n => (p n).P) (F := fun n => (p n).F)
      (X := fun n => (p n).X) (Y := fun n => (p n).Y)
      (v := fun n => (p n).x) (w := fun n => (p n).y)
      (ν := fun n => (p n).base) (π₀ := fun n => startProb (p n))
      (B := fun n => (p n).coef) (d := fun n => (p n).m) (K := K) (D := D)
      sample.offset ?_ ?_ ?_ (fun n => (p n).m_pos) sample.diverges d.G d.G_pos sample.low
    · intro l r
      filter_upwards [sample.exhausts (max (-l) r)] with n hn
      exact (Icc_subset_Icc (by linarith [le_max_left (-l) r] : -(max (-l) r) ≤ l)
        (le_max_right (-l) r)).trans hn
    · intro n
      rw [← hD n, upper_eq]
      exact (p n).upper
    · intro n
      rw [← hD n]
      exact (p n).lower

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.earlyIntegral_eq
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.same_pair_early
