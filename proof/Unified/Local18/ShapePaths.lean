import Unified.Local18.HeatNoDown
import Unified.Local18.ExtinctionLimit

/-! Common shape clock stops, r2354. A single measurable full set is
chosen before the window, level, location or time. The current upper
bound ends strictly before the crossing. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Cuts
variable {Y : Clock.Trajectory} {T t : ℝ≥0} {j a : ℝ}


def ShapePath (X : Paths.Process Ω) (u : Paths.Field Ω) (j : ℝ) (ω : Ω) : Prop :=
  IsCadlag (fun t => X t ω) ∧
  (∀ h : ℝ, 0 < h → ∀ k x : ℝ, IsCadlag (fun s => zRead (X s ω) h k x) ∧
    ∀ s : ℝ≥0, 0 < s → Function.leftLim (fun r => zRead (X r ω) h k x) s ≤ zRead (X s ω) h k x) ∧
  (∀ a : ℝ, 0 < a → IsCadlag (fun s => anchor a (X s ω)) ∧ ∀ s : ℝ≥0, 0 < s →
    Function.leftLim (fun r => anchor a (X r ω)) s ≤ anchor a (X s ω)) ∧
  ∀ T : ℝ≥0, ∀ a : ℝ, 0 < a →
    Monotone (fun n : ℕ => shapeStop X u a j (n+1) T T ω) ∧
    Tendsto (fun n : ℕ => shapeStop X u a j (n+1) T T ω) atTop
      (𝓝 (zeroTime (fun s => X s ω) T : WithTop ℝ≥0)) ∧
    (zeroTime (fun s => X s ω) T = T ∨
      ∀ v ≥ zeroTime (fun s => X s ω) T, X v ω = 0)

def StoppedReadings (X : Paths.Process Ω) (u : Paths.Field Ω) (j a b R k c B : ℝ)
    (n : ℕ) (T t : ℝ≥0) (ω : Ω) : Prop :=
  PathWindow X u j a b R k c B n T t ω ∧
  ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ shapeStop X u a j n T t ω →
    ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
      Function.leftLim (fun r => zRead (X r ω) h k x) s ∈ Icc (c * (1/(n:ℝ))) (B * n) ∧
      c * (1/(n:ℝ)) ≤ zRead (X s ω) h k x

omit m in
theorem stopped_readings {ω : Ω} (hp : ShapePath X u j ω) {b R k c B : ℝ} {n : ℕ}
    (ha : 0 < a) (hw : PathWindow X u j a b R k c B n T t ω) :
    StoppedReadings X u j a b R k c B n T t ω := by
  refine ⟨hw,fun s hs hstop h hh x hx => ?_⟩
  have hr := ha.trans_le hh.1
  have hl := hw.2 s hs hstop h hh x hx
  rw [← z_left hp.1 hs hr k x] at hl
  exact ⟨hl,hl.1.trans ((hp.2.1 h hr k x).2 s hs)⟩

def ShapeClockStops (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (j : ℝ) : Prop :=
  CommonStops P F X u j ∧
  (∀ T, IsStoppingTime F (fun ω => (zeroTime (fun s => X s ω) T : WithTop ℝ≥0))) ∧
  ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ (∀ ω ∈ G, ShapePath X u j ω) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → ∀ R k : ℝ, ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ n : ℕ, 0 < n → 0 < c * (1/(n:ℝ)) ∧ 0 < B * n ∧
        ∀ T t : ℝ≥0, ∀ ω ∈ G, StoppedReadings X u j a b R k c B n T t ω

omit [IsProbabilityMeasure P] in
theorem shape_clock_stops [F.IsComplete P] (st : CommonStops P F X u j)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hj : ∀ᵐ ω ∂P, HeatJumps (fun t => X t ω)) :
    ShapeClockStops P F X u j := by
  have ev : ∀ᵐ ω ∂P, ShapePath X u j ω := by
    filter_upwards [hc,hj,manuscript_stops st] with ω hy hp hw
    exact ⟨hy,fun _ hr => z_no_down hy hp hr,fun _ ha => anchor_no_down hy hp ha,hw⟩
  obtain ⟨N,sub,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ev)
  have good (ω) (hω : ω ∈ Nᶜ) : ShapePath X u j ω :=
    Classical.byContradiction fun h => hω (sub h)
  refine ⟨st,zero_time_stopping st,Nᶜ,hm.compl,measure_eq_zero_iff_ae_notMem.mp hn,
    good,fun a b ha hab R k => ?_⟩
  obtain ⟨c,B,hc',hB,w⟩ := path_window X u ha hab R k
  refine ⟨c,B,hc',hB,fun n hn' => ⟨(w n hn').1,(w n hn').2.1,?_⟩⟩
  intro T t ω hω
  exact stopped_readings (good ω hω) ha ((w n hn').2.2 j T t ω (good ω hω).1)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_shape_clock_stops {γ : ℝ} {W : WhiteNoise P F}
    (h : Gaussian.Solution W γ μ X u) : ShapeClockStops P F X u (2*γ) :=
  shape_clock_stops (white_common_stops h) h.paths.cadlag (white_heat_jumps h)

theorem jump_shape_clock_stops {γ : ℝ} {b : Stable.Index} {D : Stable.MarkedPRM b P F}
    (h : Stable.LocalSolution D γ μ X u) : ShapeClockStops P F X u (b.val*γ) :=
  shape_clock_stops (jump_common_stops h) h.paths.cadlag (jump_heat_jumps h)

end Unified.Local18
