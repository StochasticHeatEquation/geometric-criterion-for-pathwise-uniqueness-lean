import Law13
import Unified.Local16.Mass
import Unified.PoissonVoid
import Unified.Theory09.LeftPredictable
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
open Unified.Stable Unified.Local16
variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    {b : Unified.Stable.Index} {N : Unified.Stable.MarkedPRM b μ F}

abbrev Mark := Unified.Stable.Point
theorem count_null (N : Unified.Stable.MarkedPRM b μ F) {E : Set (Ω × Mark)}
    (hp : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))))
    (hz : (μ.prod (intensity b)) E = 0) :
    ∀ᵐ o ∂μ, ∀ p : Mark, N.N o {p} ≠ 0 → (o,p) ∉ E := by
  let A := exhaustion b
  let B (n : ℕ) := E ∩ (univ ×ˢ (A n).carrier)
  have h (n : ℕ) : ∀ᵐ o ∂μ, N.N o (Prod.mk o ⁻¹' B n) = 0 := by
    have hsub : B n ⊆ univ ×ˢ (A n).carrier := inter_subset_right
    have pred := predictable_window hp (A n)
    exact (lintegral_eq_zero_iff' (N.predictable_count_aemeasurable (A n) hsub pred)).mp
      ((N.predictable_count_lintegral (A n) hsub pred).trans (measure_mono_null inter_subset_left hz))
  filter_upwards [ae_all_iff.mpr h] with o ho
  intro p hn he
  have hmem : p ∈ ⋃ n, spanningSets (intensity b) n := by simp
  obtain ⟨n,hp⟩ := mem_iUnion.mp hmem
  exact hn (measure_mono_null (singleton_subset_iff.mpr
    (show p ∈ Prod.mk o ⁻¹' B n from ⟨he,mem_univ _,hp⟩)) (ho n))

def err (u : Unified.Paths.Field Ω) (H : ℝ≥0 × Ω → ℝ) : Set (Ω × Mark) :=
  {p | H (p.2.1,p.1) = 1 ∧ u p.2.1 p.1 p.2.2.1 ≠ 0}

theorem err_pred (hu : Unified.Paths.PredictableField F.predictable u)
    {H : ℝ≥0 × Ω → ℝ} (hm : Measurable[F.predictable] H) :
    MarkedPredictable F ((err u H).indicator (fun _ => (1:ℝ))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h1 : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => H p.1) := hm.comp measurable_fst
  have h2 : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => u p.1.1 p.1.2 p.2.1) :=
    Measurable.comp hu (measurable_fst.prodMk measurable_snd.fst)
  exact (measurable_const (a := (1:ℝ))).indicator
    ((measurableSet_eq_fun h1 measurable_const).inter (measurableSet_eq_fun h2 measurable_const).compl)

def prior (X : Unified.Paths.Process Ω) (o : Ω) (s : ℝ≥0) :=
  ((Function.leftLim (fun t => X t o) s).mass : ℝ)

theorem pred_prior (path : Unified.Paths.PathData μ F α ν X u) :
    ∃ H : ℝ≥0 × Ω → ℝ, Measurable[F.predictable] H ∧
      ∀ᵐ o ∂μ, ∀ s : ℝ≥0, 0 < s → H (s,o) = Real.exp (-prior X o s) := by
  have ad : Adapted F (fun t o => ((X t o).mass : ℝ)) := fun t =>
    Unified.Clock.measurable_mass.comp (path.adapted t)
  obtain ⟨H,hH,_,e⟩ := predict_left_exp (Z := prior X) ad (P := μ) (by
    filter_upwards [path.cadlag] with o ho
    intro s _
    exact ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
      (ho.tendsto_nhdsLT_leftLim s))
  exact ⟨H,hH,e⟩
