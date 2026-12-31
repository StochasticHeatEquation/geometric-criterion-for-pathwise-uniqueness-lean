import Unified.Local16.VectorSplit

/-! Stop the finite vector test at unit scalar cost. This gives the capped
pathwise cost under the tilted law, uniformly in its random intensity. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}
  {g : Ω × Point → ℝ}

theorem vector_gate (h : Vector.Pred F H) (hg : SimpleWindow a F g)
    (hd : ∀ z, ‖H z‖ ≤ |g z|) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) H
    let R := risk a Q g T
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤ R +
      (2 * R / ENNReal.ofReal (ε/2)^2 + 3 * R / ENNReal.ofReal (ε/2)) := by
  intro Q J R
  let S := gate a g T
  have hk : Vector.Pred F (S.indicator H) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
    unfold Vector.Pred at h ⊢
    exact h.indicator (measurable_fst (β := ℝ × ℝ) ((ht measurableSet_Iic).inter
      (spent_pred hg.pred hg.finite 1)))
  have he (z) : ‖S.indicator H z‖ ≤ |S.indicator g z| := by
    by_cases hz : z ∈ S <;> simp [hz,hd]
  have hr := risk_gate hg Q T
  have hl' := (c.vector_split D hl hu hb hk (hg.gated T) he T hε).trans
    (add_le_add (ENNReal.div_le_div_right (mul_le_mul_right hr 2) _)
      (ENNReal.div_le_div_right (mul_le_mul_right hr 3) _))
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans
    (add_le_add (risk_stop hg.pred a Q T) hl'))
  rintro ω ⟨t,ht,hw⟩
  rcases lt_or_ge 1 (spent a g ω T) with hx|hx
  · exact Or.inl hx
  refine Or.inr ⟨t,ht,?_⟩
  have hu' (p : Point) (hp : p ∈ before t) : S.indicator H (ω,p) = H (ω,p) := by
    have hpT := (show p.1 ≤ t from hp).trans ht
    exact indicator_of_mem (show (ω,p) ∈ S from ⟨hpT,(spent_mono a g ω hpT).trans hx⟩) _
  unfold Vector.compensated
  rw [setIntegral_congr_fun (before_meas t) hu',
    setIntegral_congr_fun (before_meas t)
      (fun p hp => congrArg ((1+c.field l u (ω,p)) • ·) (hu' p hp))]
  exact hw

end Unified.Local16.Control
