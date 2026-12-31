/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/Interpolation.lean. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith

/-! The interpolation step of marked-clock, uniform over all approximation indices. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace G17Closed.Conditional
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev Field (Ω : Type*) := Ω → ℝ × ℝ → ℝ≥0∞

def mass (m : Measure (ℝ × ℝ)) (v : Field Ω) (ω : Ω) :=
  ∫⁻ p, v ω p ∂m

def normP (m : Measure (ℝ × ℝ)) (p : ℝ) (v : Field Ω) (ω : Ω) :=
  (∫⁻ z, (v ω z) ^ p ∂m) ^ (1 / p : ℝ)

def uniform (c : ℕ → ℝ≥0∞) := ⨆ n : ℕ, ⨆ _ : 2 ≤ n, c n

/-- The two estimates of marked-second-norm for a fixed horizon.
The factor with exponent zero is one, even at a zero base. -/
def SecondEstimate (P : ℕ → Measure Ω) (m : Measure (ℝ × ℝ)) (α γ : ℝ)
    (v a : ℕ → Field Ω) : Prop :=
  uniform (fun n => ∫⁻ ω, normP m 2 (v n) ω ∂P n) < ∞ ∧
  ∀ n, 2 ≤ n → ∀ S : Set (ℝ × ℝ), MeasurableSet S →
    (∫⁻ ω, normP (m.restrict S) α (a n) ω ∂P n) ≤
      (∫⁻ ω, mass (m.restrict S) (v n) ω ∂P n) ^ ((2 - α * γ) / α) *
      (∫⁻ ω, normP m 2 (v n) ω ∂P n) ^ (2 * (α * γ - 1) / α)

def ClockBounds (P : ℕ → Measure Ω) (m : Measure (ℝ × ℝ)) (α : ℝ)
    (v a : ℕ → Field Ω) (tail : ℝ → Set (ℝ × ℝ)) : Prop :=
  uniform (fun n => ∫⁻ ω, mass m (v n) ω + normP m 2 (v n) ω +
      normP m α (a n) ω ∂P n) < ∞ ∧
  Tendsto (fun A => uniform (fun n =>
    ∫⁻ ω, mass (m.restrict (tail A)) (v n) ω +
      normP (m.restrict (tail A)) α (a n) ω ∂P n)) atTop (𝓝 0)

private theorem le_uniform (c : ℕ → ℝ≥0∞) (n : ℕ) (hn : 2 ≤ n) : c n ≤ uniform c :=
  le_iSup_of_le n (le_iSup_of_le hn le_rfl)

theorem interpolation_clock (P : ℕ → Measure Ω) (m : Measure (ℝ × ℝ)) [SFinite m]
    {α γ : ℝ} (hα : 1 < α) (hα' : α ≤ 2) (hγ : 1 / α ≤ γ) (hγ' : γ < 1)
    (v a : ℕ → Field Ω) (hm : ∀ n, 2 ≤ n → Measurable (Function.uncurry (v n)))
    (tail : ℝ → Set (ℝ × ℝ)) (ht : ∀ A, MeasurableSet (tail A))
    (hfull : uniform (fun n => ∫⁻ ω, mass m (v n) ω ∂P n) < ∞)
    (hsmall : Tendsto (fun A => uniform (fun n =>
      ∫⁻ ω, mass (m.restrict (tail A)) (v n) ω ∂P n)) atTop (𝓝 0))
    (hsecond : SecondEstimate P m α γ v a) : ClockBounds P m α v a tail := by
  let p := (2 - α * γ) / α
  let q := 2 * (α * γ - 1) / α
  have hpos : 0 < α := by linarith
  have hp : 0 < p := div_pos (by nlinarith) hpos
  have hq : 0 ≤ q := div_nonneg (by nlinarith [(div_le_iff₀ hpos).mp hγ]) hpos.le
  let hnrm := fun n => ∫⁻ ω, normP m 2 (v n) ω ∂P n
  let H := uniform hnrm
  have hH : H < ∞ := hsecond.1
  have hQ := ENNReal.rpow_lt_top_of_nonneg hq hH.ne
  let fm (S : Set (ℝ × ℝ)) := fun n => ∫⁻ ω, mass (m.restrict S) (v n) ω ∂P n
  let F (S : Set (ℝ × ℝ)) := uniform (fm S)
  have bound (S) (hS : MeasurableSet S) (n) (hn : 2 ≤ n) :
      (∫⁻ ω, normP (m.restrict S) α (a n) ω ∂P n) ≤ (F S) ^ p * H ^ q :=
    (hsecond.2 n hn S hS).trans (mul_le_mul'
      (ENNReal.rpow_le_rpow (le_uniform (fm S) n hn) hp.le)
      (ENNReal.rpow_le_rpow (le_uniform hnrm n hn) hq))
  have meas (n) (hn : 2 ≤ n) (S : Set (ℝ × ℝ)) :
      Measurable (mass (m.restrict S) (v n)) := (hm n hn).lintegral_prod_right'
  constructor
  · have hf : F univ < ∞ := by simpa [F, fm] using hfull
    refine lt_of_le_of_lt (b := F univ + H + (F univ) ^ p * H ^ q) ?_
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hf, hH⟩,
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le hf.ne) hQ⟩)
    refine iSup_le fun n => iSup_le fun hn => ?_
    have hmv : Measurable (mass m (v n)) := by simpa using meas n hn univ
    have hnv : Measurable (normP m 2 (v n)) := by
      apply ENNReal.continuous_rpow_const.measurable.comp
      exact (ENNReal.continuous_rpow_const.measurable.comp (hm n hn)).lintegral_prod_right'
    dsimp only
    rw [lintegral_add_left (show Measurable (fun ω => mass m (v n) ω + normP m 2 (v n) ω) from hmv.add hnv), lintegral_add_left hmv]
    have hb := bound univ MeasurableSet.univ n hn
    rw [Measure.restrict_univ] at hb
    refine add_le_add (add_le_add ?_ (le_uniform hnrm n hn)) hb
    unfold F fm
    rw [Measure.restrict_univ]
    exact le_uniform (fun i => ∫⁻ ω, mass m (v i) ω ∂P i) n hn
  · have hlim : Tendsto (fun A => F (tail A)) atTop (𝓝 0) := hsmall
    have haux := hlim.add (ENNReal.Tendsto.mul_const (hlim.ennrpow_const p) (.inr hQ.ne))
    rw [ENNReal.zero_rpow_of_pos hp, zero_mul, add_zero] at haux
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds haux
      (fun _ => bot_le) ?_
    intro A
    refine iSup_le fun n => iSup_le fun hn => ?_
    dsimp only
    rw [lintegral_add_left (meas n hn _)]
    exact add_le_add (le_uniform (fm (tail A)) n hn) (bound _ (ht A) n hn)

end
end G17Closed.Conditional
