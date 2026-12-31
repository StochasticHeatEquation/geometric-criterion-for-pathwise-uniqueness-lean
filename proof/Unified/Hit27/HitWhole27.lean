import Unified.Hit27.HitInputs27

/- Original hit-exceedance-tail grid. At each sample the stopped
   inequality holds for every lower state satisfying G and the small
   mass-difference test. Restricting to E and the selected hit gives
   the statement. No convergence assumption occurs in the hypotheses
   beyond the ordinary coefficient convention. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30 Local16
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)
open Unified.Local17.Physical (powerIndex)
open HitLimit27 (Exhausts power_limit)
universe w
set_option maxHeartbeats 1800000
variable {α γ : ℝ}

def gridJ (u Δ : ℝ) := ⌊lag u / Δ⌋₊
def sample (u Δ : ℝ) (s : ℝ≥0) (i : Fin (gridJ u Δ)) : ℝ≥0 :=
  ((s:ℝ)+u+i.val*Δ).toNNReal
def endpoint (u : ℝ) (s : ℝ≥0) : ℝ≥0 := ((s:ℝ)+u+2*lag u).toNNReal
def duration (u Δ : ℝ) (i : Fin (gridJ u Δ)) : ℝ≥0 :=
  (2*lag u-i.val*Δ).toNNReal

theorem sample_grid {u Δ : ℝ} (hu : 0 < u) (hd : 0 < Δ) (s : ℝ≥0)
    (i : Fin (gridJ u Δ)) :
    (lag u ≤ (duration u Δ i : ℝ) ∧ (duration u Δ i : ℝ) ≤ 2*lag u) ∧
      sample u Δ s i + duration u Δ i = endpoint u s := by
  obtain ⟨hv,he⟩ := sample_durations hu hd i s
  refine ⟨hv,?_⟩
  have hl := lag_pos hu
  apply NNReal.eq
  rw [NNReal.coe_add,sample,endpoint,Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  exact he

theorem hit_exceedance_tail_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ξ : ℕ → Type w} [m : ∀ n, MeasurableSpace (Ξ n)]
    {P : ∀ n, Measure (Ξ n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} [hF : ∀ n, (F n).IsComplete (P n)]
    [hR : ∀ n, (F n).IsRightContinuous]
    {D : ∀ n, Driver (P n) (F n) α} {B : ℕ → Fixed α} {ν : ℕ → State}
    {U : ∀ n, Paths.Process (Ξ n)} {y : ∀ n, Paths.Field (Ξ n)},
    Exhausts B → (∀ n, SchemePath (D n) (B n).scheme γ (ν n) (U n) (y n)) →
    ∃ Q : ℕ → ℝ≥0 → Terminal, (∀ n, Actual (D n) (B n) γ (U n) (Q n)) ∧
      L30Inputs.{w} Q α γ ∧
      ∀ (u R b : ℝ), 0 < u → u ≤ 1 → 7 ≤ |log u| → 8 ≤ R → 0 ≤ b →
        ∀ Δ : ℝ, 0 < Δ →
        ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
          Tendsto (fun n => e n / gap) atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 2 →
            (∀ i, ZeroError (Q n (duration u Δ i)) (test x R u b)
              (duration u Δ i) (powerIndex α γ + 1/2) C (e n)) ∧
            ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ M : ℝ, ∀ s₁ : ℝ≥0, ∀ {σ : Ξ n → WithTop ℝ≥0}
              (hσ : IsStoppingTime (F n) σ),
            HitTail (P n) (U n) (sample u Δ s₁) (endpoint u s₁) hσ x R u b
              (powerIndex α γ) (powerIndex α γ + 1/2) C C₁ M (e n/gap) := by
  obtain ⟨C,hC,H⟩ := short_zero.{w} ha hg
  refine ⟨C,hC,?_⟩
  intro Ξ m P hP F hF hR D B ν U y hb h
  obtain ⟨Q,hq,hi⟩ := ordinary_inputs (D := D) (B := B) ha hg hb h
  refine ⟨Q,hq,hi,?_⟩
  intro u R b hu hu1 hl hr hb' Δ hd
  have hk := index_nonneg ha hg
  have hv (i : Fin (gridJ u Δ)) := (sample_grid hu hd 0 i).1
  have ht (i : Fin (gridJ u Δ)) : 0 < duration u Δ i :=
    NNReal.coe_pos.mp ((lag_pos hu).trans_le (hv i).1)
  have htests : ∀ f ∈ hitFamily R u b, Test f (((u^b)^2)⁻¹) := by
    rintro f ⟨x,_,rfl⟩
    exact test_ok hu x R b
  have hz : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ f ∈ hitFamily R u b,
      ZeroError (Q n (duration u Δ i)) f (duration u Δ i)
        (powerIndex α γ + 1/2) C ε := by
    intro ε hε
    apply Filter.eventually_all.mpr
    intro i
    exact H Q hi _ (ht i) _ _ htests (uniform_decay R u b) ε hε
  obtain ⟨e,he,het,hw⟩ := vanishing_error hz
  refine ⟨e,he,het,fixed_grid_error het,?_⟩
  filter_upwards [hw] with n hn x hx
  have hs (i : Fin (gridJ u Δ)) := hn i (test x R u b) ⟨x,hx,rfl⟩
  refine ⟨hs,?_⟩
  intro C₁ hc M s₁ σ hσ
  exact actual_hit_at (hq n) (sample u Δ s₁) (duration u Δ) (endpoint u s₁) hσ
    (fun i => (sample_grid hu hd s₁ i).2) hu hu1 hl hk hb' (by positivity) hr hc
    (zero_le_one.trans hC) hv (fun i S => hs i (S.restrict (Metric.ball x (R*√u)))) M

end Unified.Hit27
