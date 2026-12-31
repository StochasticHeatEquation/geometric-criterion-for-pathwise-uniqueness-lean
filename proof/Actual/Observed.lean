import Actual.Selection
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}

variable {ι : Stable.Index} {k : ℕ}

def rect (m : ℕ) (c : Node) : Test := fun z =>
  (tile m c).indicator (fun _ => 1) (z.1,z.2)

theorem rect_meas (m : ℕ) (c : Node) : Measurable (rect m c) :=
  (measurable_const.indicator (tile_meas m c)).comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)

def trace (N : Ω → Measure Point) (ν : Measure Point) (m : ℕ) (c : Node) :=
  finiteNoise N ν (fun _ z => max z.2.2 0) (rect m c)

def Recorded (P : Measure Ω) (idx : Record) (A : Ω → ArrayR) (N : Ω → Measure Point)
    (ν : Measure Point) :=
  ∀ m c, 2 ≤ c.1 → trace N ν m c =ᵐ[P] fun ω => A ω (idx m c)

theorem select_read (L : Layer ι k) (ν : Measure Point) {f : Point → ℝ} (hf : Measurable f) :
    (∫ z, f z * max z.2.2 0 ∂select L ν) =
      ∫ z, f (relabel L z) * weight L z.2.2 ∂ν := by
  rw [select, integral_map (f:=fun z => f z * max z.2.2 0) (relabel_meas L).aemeasurable
    (hf.mul ((measurable_snd.comp measurable_snd).max measurable_const)).aestronglyMeasurable,
    ← integral_indicator (markSet_meas L)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.2.2 ∈ L.S
  · rw [indicator_of_mem (show z ∈ markSet L from ⟨mem_univ _,mem_univ _,hz⟩),
      weight,indicator_of_mem hz]
    simp [relabel,max_eq_left (L.limits _ hz).1]
  · simp [weight,hz,markSet]

theorem cell_window (L : Layer ι k) (hc : 2 ≤ c.1) (m : ℕ) :
    SimpleWindow ι F (atom (weight L) m c (fun _ => 1)) := by
  refine ⟨atom_pred hc measurable_const (weight_meas _),⟨k,?_⟩,
    ⟨window L (stop m c) (cell m c).carrier (cell m c).measurable (cell m c).finiteVolume,?_⟩⟩
  · intro z
    by_cases hz : ((z.2.1:ℝ),z.2.2.1) ∈ tile m c
    · simpa [atom,lift,hz] using weight_bound L z.2.2.2
    · simp [atom,lift,hz]
  · intro z hz
    by_cases ht : ((z.2.1:ℝ),z.2.2.1) ∈ tile m c
    · obtain ⟨hs,hy⟩ := (tile_eq hc _ _).mp ht
      have hu : z.2.2.2 ∉ L.S := fun h => hz ⟨⟨bot_le.trans_lt hs.1,hs.2⟩,hy,h⟩
      simp [atom,lift,weight,hu]
    · simp [atom,lift,ht]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM ι P F} {idx : Record} {A : Ω → ArrayR}

theorem window_integral (D : MarkedPRM ι P F) {f : Ω × Point → ℝ}
    (h : SimpleWindow ι F f) : Compensated D f (D.value f) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨S,hS⟩ := h.support
  have h1 : LocalOne ι P f := fun _ => ae_of_all _ fun ω =>
    (MarkedPRM.finite_section S h.pred hB hS ω S.finite).integrableOn.hasFiniteIntegral
  exact ((D.canonical_iff f _).mp (D.converges_one h.pred h1)).compensated h.pred h1.localCost

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem cell_value (D : MarkedPRM ι P F) (L : Layer ι k)
    (hc : 2 ≤ c.1) {T : ℝ≥0} (ht : stop m c ≤ T) :
    D.value (atom (weight L) m c (fun _ => 1)) T =
      trace (fun ω => select L (D.N ω)) (select L (intensity ι)) m c := by
  funext ω
  have he (ν : Measure Point) :
      (∫ z in {z : Point | z.1 ≤ T}, atom (weight L) m c (fun _ => 1) (ω,z) ∂ν) =
      finiteRead (select L ν) (fun z => max z.2.2 0) (rect m c) := by
    have hm : Measurable (fun z : Point => rect m c (z.1,z.2.1)) := (rect_meas m c).comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd (α:=ℝ≥0) (β:=ℝ × ℝ))))
    rw [finiteRead,select_read L ν (f:=fun z => rect m c (z.1,z.2.1)) hm,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro z hz
      have hn : ((z.1:ℝ),z.2.1) ∉ tile m c := fun h => hz (((tile_eq hc _ _).mp h).1.2.trans ht)
      simp [atom,lift,hn]
  exact congrArg₂ (· - ·) (he (D.N ω)) (he (intensity ι))

theorem observed (L : Layer ι k)
    (h : Recorded P idx A (fun ω => select L (D.N ω)) (select L (intensity ι))) :
    JumpArray D (weight L) idx A := by
  intro m c hc
  refine ⟨_,window_integral D (cell_window L hc m),?_⟩
  intro T ht
  rw [cell_value D L hc ht]
  exact h _ _ hc
end SHEClosed.Actual.Limit
