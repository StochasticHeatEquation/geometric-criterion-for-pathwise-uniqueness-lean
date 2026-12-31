import Frame16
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
variable {p : TXH → ℝ} {S₀ R₀ B₀ : ℝ}


theorem pull_integral (T R a b : ℝ) (m : TXH → ℝ) (hm : Continuous m)
    (G : Point Ω → ℝ) (mg : Measurable G)
    (eq : ∀ u : Point Ω, a < u.2.2 → G u = m (u.1.1,u.2.1,u.2.2)) :
    Integrable G (boxVol μ T R a b) := by
  let Q : Set TXH := Icc 0 T ×ˢ (Icc (-R) R ×ˢ Icc a b)
  have co : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := co.exists_bound_of_continuousOn hm.continuousOn
  have t : ∀ᵐ u ∂boxVol μ T R a b, u.1.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have x : ∀ᵐ u ∂boxVol μ T R a b, u.2.1 ∈ Ioc (-R) R :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have h : ∀ᵐ u ∂boxVol μ T R a b, u.2.2 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
  refine (integrable_const B).mono' mg.aestronglyMeasurable ?_
  filter_upwards [t,x,h] with u ut ux uh
  rw [eq u uh.1]
  exact hB _ ⟨⟨ut.1.le,ut.2⟩,⟨ux.1.le,ux.2⟩,⟨uh.1.le,uh.2⟩⟩

theorem coeff_integrals (sm : ContDiff ℝ ∞ p) (ha : 0 < a) (b R T σ : ℝ) :
    Integrable (ca a σ (φ₀ p) (φh p)) (boxVol μ T R a b) ∧
    Integrable (cb a (φs p)) (boxVol μ T R a b) ∧
    Integrable (cc a (φxx p)) (boxVol μ T R a b) := by
  have h₀ := sm.continuous
  have hh := (hsmooth p sm).continuous
  have ht := (tsmooth p sm).continuous
  have hx := (xxsmooth p sm).continuous
  have hq : Continuous (fun q : TXH => q.2.2) := continuous_snd.snd
  have mc : Measurable (fun u : Point Ω => (u.1.1,u.2.1,u.2.2)) := by fun_prop
  have mh : Measurable (atH a : Point Ω → ℝ) :=
    (posH_meas a).comp (measurable_snd.comp measurable_snd)
  have e (u : Point Ω) (h : a < u.2.2) : atH a u = u.2.2 := if_pos (ha.trans h)
  refine ⟨pull_integral T R a b _ ((h₀.add (hq.mul hh)).add ((continuous_const (y:=σ)).mul h₀)) _
      (((h₀.measurable.comp mc).add (mh.mul (hh.measurable.comp mc))).add
        ((measurable_const (a:=σ)).mul (h₀.measurable.comp mc))) ?_,
    pull_integral T R a b _ (hq.neg.mul ht) _ (mh.neg.mul (ht.measurable.comp mc)) ?_,
    pull_integral T R a b _ ((hq.neg.div_const 2).mul hx) _
      ((mh.neg.div (measurable_const (a:=(2:ℝ)))).mul (hx.measurable.comp mc)) ?_⟩
  · intro u h;rw [ca,e u h];rfl
  · intro u h;rw [cb,e u h];rfl
  · intro u h;rw [cc,e u h];rfl
