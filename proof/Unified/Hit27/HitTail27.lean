import Unified.Hit27.HitCompact27
import Mathlib.MeasureTheory.Measure.Sub

/- At a hit we assume only the ordered lower state Y, the two inequalities
   in G, and the bound on the mass difference. All are pointwise conditions
   on the chosen event. The uniform remainder is independent of the clock
   origin, test centre, hit selection, and sample point. -/
noncomputable section
open MeasureTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30 Local16
open Unified.Local17.Physical (powerIndex)
universe w z

theorem decompose {S Y : State} (ho : Y.toMeasure ≤ S.toMeasure) :
    ∃ Z : State, S = Y + Z ∧ mass Z = mass S - mass Y := by
  let Z : State := ⟨S.toMeasure-Y.toMeasure,inferInstance⟩
  have he : S = Y + Z := by
    rw [add_comm]
    apply Subtype.ext
    exact (Measure.sub_add_cancel_of_le ho).symm
  refine ⟨Z,he,?_⟩
  rw [he]
  unfold mass
  rw [FiniteMeasure.toMeasure_add,measureReal_add_apply,add_sub_cancel_left]

variable {α γ k a b R x u C C₁ ε M : ℝ} {J : ℕ}

def HitTail {Ω : Type z} [m : MeasurableSpace Ω] (P : Measure Ω)
    {F : Filtration ℝ≥0 m} (X : Paths.Process Ω)
    (r : Fin J → ℝ≥0) (vStar : ℝ≥0) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) (x R u b k a C C₁ M err : ℝ) : Prop :=
  ∀ᵐ w ∂P, ∀ i, σ w = r i → ∀ Y : State, Y.toMeasure ≤ (X (r i) w).toMeasure →
    Y.toMeasure.real (Metric.ball x (R*√u)) ≤ C₁*u^b →
    HeatStart.evolve Y (2*u) x ≤ C₁*u^k →
    mass (X (r i) w) - mass Y ≤ u^b →
    P[flag (X vStar) x R u b | hσ.measurableSpace] w ≤
      leading C C₁*u^b*(lag u)^(-a) + remainder b (M+1) (C₁+1)*u^M + err

theorem actual_hit_at {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {B : Local16.Strong.Fixed α}
    {X : Paths.Process Ω} {Q : ℝ≥0 → Terminal} (h : Actual D B γ X Q)
    (r v : Fin J → ℝ≥0) (vStar : ℝ≥0) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) (heq : ∀ i, r i + v i = vStar)
    (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hR : 8 ≤ R) (hc : 0 ≤ C₁) (hC : 0 ≤ C)
    (hgrid : ∀ i, lag u ≤ (v i:ℝ) ∧ (v i:ℝ) ≤ 2*lag u)
    (hs : ∀ i, InsideError (Q (v i)) x R u b (v i) a C ε)
    (M : ℝ) :
    HitTail P X r vStar hσ x R u b k a C C₁ M (ε/gap) := by
  have hX := (h.adapted vStar).mono (F.le _) le_rfl
  unfold HitTail
  apply ae_all_iff.mpr
  intro i
  have hi : 0 < v i := NNReal.coe_pos.mp ((lag_pos hu).trans_le (hgrid i).1)
  have hA : MeasurableSet {w | σ w = r i} :=
    hσ.measurableSpace_le _ (hσ.measurableSet_eq' _)
  have slice := (ae_restrict_iff' hA).mp
    (stopped_slice (P:=P) hσ (r i) (flag (X vStar) x R u b))
  have hr := h.restart (r i) (v i) _ _ (test_ok hu x R b)
  rw [heq i] at hr
  have hcomp := actual_comparison h (test_ok hu x R b) hi
  filter_upwards [slice,conditional_test (P:=P) hX hu (F.le (r i)) x R b,hr]
    with w hw ht he
  intro hh Y ho hmass hy hd
  obtain ⟨Z,hz,hm⟩ := decompose ho
  rw [hw hh]
  rw [he,hz] at ht
  have hbound := ht.trans (deterministic_compact hu hu1 hl hk hb ha (hgrid i).1
    (hgrid i).2 hR hc hC (hs i) hcomp Y Z hy hmass (hm.le.trans hd) M)
  rw [mul_comm] at hbound
  refine ((le_div_iff₀ gap_pos).mpr hbound).trans_eq ?_
  unfold leading remainder
  ring

/-- PowerLimit is the remaining one-dimensional regularization input.
    Q n is fixed before the error is chosen. Actual is constructed by
    actual_restart on the original driver and is only needed at index n.
    The exceptional event may depend on the centre, as for conditional
    expectation on the original probability space. -/
theorem hit_exceedance_tail (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u R b : ℝ), 0 < u → u ≤ 1 → 7 ≤ |log u| →
      8 ≤ R → 0 ≤ b →
      ∀ (J : ℕ) (v : Fin J → ℝ≥0), (∀ i, lag u ≤ (v i:ℝ) ∧ (v i:ℝ) ≤ 2*lag u) →
      ∀ Q : ℕ → ℝ≥0 → Terminal, (∀ n t μ, IsProbabilityMeasure (Q n t μ)) →
      (∀ i, PowerLimit.{w} (fun n => Q n (v i)) α γ (v i)) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 2 → ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ M : ℝ,
          ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
            {D : ClockRoot.Driver P F α} {B : Local16.Strong.Fixed α} {X : Paths.Process Ω},
          Actual D B γ X (Q n) →
          ∀ (r : Fin J → ℝ≥0) (vStar : ℝ≥0) {σ : Ω → WithTop ℝ≥0}
            (hσ : IsStoppingTime F σ), (∀ i, r i + v i = vStar) →
          HitTail P X r vStar hσ x R u b (powerIndex α γ) (powerIndex α γ+1/2)
            C C₁ M (e n) := by
  obtain ⟨C,hC,H⟩ := compact_grid.{w} ha hg
  refine ⟨C,hC,?_⟩
  intro u R b hu hu1 hl hR hb J v hv Q hp hlim
  have hk := index_nonneg ha hg
  obtain ⟨e,he,het,hs⟩ := H u R b hu J (fun i => (v i:ℝ))
    (fun i => (lag_pos hu).trans_le (hv i).1) (fun i n => Q n (v i))
    (fun i n => hp n (v i)) hlim
  refine ⟨fun n => e n / gap,fun n => div_nonneg (he n) gap_pos.le,
    fixed_grid_error het,?_⟩
  filter_upwards [hs] with n hn
  intro x hx C₁ hc M Ω m P hP F hF hR' D B X hh r vStar σ hσ hr
  exact actual_hit_at hh r v vStar hσ hr hu hu1 hl hk hb (by positivity)
    hR hc (zero_le_one.trans hC) hv (fun i => hn i x hx) M

theorem sample_durations {Δ : ℝ} (hu : 0 < u) (hd : 0 < Δ)
    (i : Fin ⌊lag u/Δ⌋₊) (s₁ : ℝ) :
    let v := (2*lag u-i.val*Δ).toNNReal
    (lag u ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*lag u) ∧
      s₁+u+i.val*Δ+(v:ℝ) = s₁+u+2*lag u := by
  obtain ⟨hi,hj⟩ := grid_lag hu hd s₁ i
  have hv : 0 ≤ 2*lag u-i.val*Δ := by linarith [lag_pos hu]
  dsimp only
  rw [Real.coe_toNNReal _ hv]
  exact ⟨⟨by linarith,by linarith⟩,by ring⟩

end Unified.Hit27
