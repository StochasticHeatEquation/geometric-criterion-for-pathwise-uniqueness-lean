import Formula14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable {b R : ℝ} [IsProbabilityMeasure μ]
local notation "dV" => boxVol μ D.T R a b

theorem diff_meas {Y : Type} [MeasurableSpace Y] {mY : Measure Y}
    (f : Y → ℝ → ℝ) (y g : Y → ℝ)
    (m : ∀ t, AEStronglyMeasurable (fun p => f p (y p + t)) mY)
    (d : ∀ᵐ p ∂mY, HasDerivAt (f p) (g p) (y p)) : AEStronglyMeasurable g mY := by
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have e : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < 1 / ((n:ℝ)+1) by positivity⟩
  have m₀ : AEStronglyMeasurable (fun p => f p (y p)) mY := by simpa using m 0
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun n p => (ε n)⁻¹ • (f p (y p + ε n) - f p (y p))) (fun n =>
      ((m (ε n)).sub m₀).const_smul ((ε n)⁻¹)) ?_
  exact d.mono fun _ h => h.tendsto_slope_zero_right.comp e

theorem joint [IsSFiniteKernel D.m]
    (good : ∀ᵐ z ∂ST μ D.T, Good D ρ z) :
    AEStronglyMeasurable (hPsi P D ha A ρ) dV ∧ AEStronglyMeasurable (xxH P D ha A ρ) dV := by
  obtain ⟨rn,_⟩ := P.path_readable D (fun p : Point Ω => p.1.2) (fun p => p.1.1)
    (atH a) (fun p => p.2.1) (fun _ => posH_pos ha _) (by fun_prop) (by fun_prop)
    ((posH_meas a).comp (measurable_snd.comp measurable_snd)) (by fun_prop)
  have mp : Measurable (valPsi P D ha A) := (P.tests_meas A (win P D ha).now rn).1
  have mf : Measurable (valH P D ha A) := (P.tests_meas A (win P D ha).now rn).2.2
  have hg := pull_good D (a:=a) μ R b good
  constructor
  · apply diff_meas (fun p r => valPsi P D ha A (p.1,p.2.1,r)) (fun p => p.2.2)
    · intro t
      exact (mp.comp (show Measurable (fun p : Point Ω => (p.1,p.2.1,p.2.2+t)) by fun_prop)).aestronglyMeasurable
    have h : ∀ᵐ p ∂dV, p.2.2 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [hg,h] with p hp hr
    exact scale_at P ha A hp (ha.trans hr.1) _
  · apply diff_meas (fun p x => xH P ha A D (p.1,x,p.2.2)) (fun p => p.2.1)
    · intro t
      apply diff_meas (fun p x => valH P D ha A (p.1,x,p.2.2)) (fun p => p.2.1+t)
      · intro s
        exact (mf.comp (show Measurable (fun p : Point Ω => (p.1,p.2.1+t+s,p.2.2)) by fun_prop)).aestronglyMeasurable
      exact hg.mono fun p hp => (space_at P ha A hp _ _).1
    exact hg.mono fun p hp => (space_at P ha A hp _ _).2
