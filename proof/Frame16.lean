import Lines16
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

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

open scoped ContDiff
def Interior (p : TXH → ℝ) (a b R t : ℝ) :=
  ∀ q ∈ tsupport p, q.1 ∈ Ioo 0 t ∧ q.2.1 ∈ Ioo (-R) R ∧ q.2.2 ∈ Ioo a b

theorem frame (p : TXH → ℝ) (cp : HasCompactSupport p)
    (ip : ∀ q ∈ tsupport p, 0 < q.1 ∧ 0 < q.2.2) :
    ∃ (a b R : ℝ) (T : ℝ≥0), 0 < a ∧ a < b ∧ 0 < R ∧ 0 < T ∧ Interior p a b R T := by
  have ck : IsCompact (tsupport p) := cp
  have lower : ∃ a : ℝ, 0 < a ∧ ∀ q ∈ tsupport p, a < q.2.2 := by
    by_cases e : (tsupport p).Nonempty
    · obtain ⟨z,hz,w⟩ := ck.exists_isMinOn e (f:=fun q => q.2.2)
        (continuous_snd.snd.continuousOn)
      have h := (ip z hz).2
      exact ⟨z.2.2/2,half_pos h,fun q hq => (half_lt_self h).trans_le (w hq)⟩
    exact ⟨1,one_pos,fun q hq => (e ⟨q,hq⟩).elim⟩
  obtain ⟨a,hp,ha⟩ := lower
  obtain ⟨C₁,h₁⟩ := ck.exists_bound_of_continuousOn (f:=fun q => q.1) continuous_fst.continuousOn
  obtain ⟨C₂,h₂⟩ := ck.exists_bound_of_continuousOn (f:=fun q => q.2.1)
    continuous_snd.fst.continuousOn
  obtain ⟨C₃,h₃⟩ := ck.exists_bound_of_continuousOn (f:=fun q => q.2.2)
    continuous_snd.snd.continuousOn
  let U := |C₁|+1
  have pu : 0 < U := by unfold U;positivity
  refine ⟨a,a+|C₃|+1,|C₂|+1,⟨U,pu.le⟩,hp,by linarith [abs_nonneg C₃],
    by positivity,pu,?_⟩
  intro q hq
  have lt := h₁ q hq
  have lx := h₂ q hq
  have lh := h₃ q hq
  simp only [Real.norm_eq_abs] at lt lx lh
  refine ⟨⟨(ip q hq).1,?_⟩,abs_lt.mp ?_,ha q hq,?_⟩
  · change q.1 < |C₁|+1
    linarith [le_abs_self q.1,le_abs_self C₁]
  · linarith [le_abs_self C₂]
  · linarith [le_abs_self C₃,le_abs_self q.2.2]

theorem face_zeros {p : TXH → ℝ} {t x h : ℝ} (hx : (t,x,h) ∉ tsupport p) :
    φ₀ p t x h = 0 ∧ φx p t x h = 0 := by
  have e := notMem_tsupport_iff_eventuallyEq.mp hx
  have dx : (fun z => p (t,z,h)) =ᶠ[𝓝 x] 0 := e.comp_tendsto
    ((show Continuous (fun z : ℝ => (t,z,h)) by fun_prop).tendsto x)
  exact ⟨e.eq_of_nhds,by rw [φx,dx.deriv_eq];simp⟩
