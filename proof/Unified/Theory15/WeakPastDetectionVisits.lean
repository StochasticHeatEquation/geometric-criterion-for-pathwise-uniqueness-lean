import Unified.Theory15.WeakPastDetectionCover
import Unified.Theory15.WeakPastDetectionDyadic
import Unified.Theory14.StrictEndpoint
import Unified.Local17.FocusedMany
import Unified.Local17.WeakHeat

/-! At each visit, use the conditional law at the actual past state.
The finite counts refer to the recovered terminal boundary on (-2,2).
Only countably many deterministic windows are used for the visits. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology ENat
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15 Unified.Theory14.StrictVisits
open SHEClosed.Actual SHEClosed.Joint CriticalGeometry
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ b M : ℝ}

theorem boundary_weak_heat (sol : BoundaryPower P F μ X u K α γ) (ne : μ ≠ 0) :
    realizedHeat K α μ P F X u := by
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
  · exact white_weak_heat ne h
  · exact jump_weak_heat ne h

theorem terminal_boundary_past_many (sol : BoundaryPower P F μ X u K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    PastVersion P (past F hb.1 hb.2) (many (terminalBoundary X) j) := by
  let G := past F hb.1 hb.2
  let S := {ω | Tendsto (fun n => X (whenPast b n) ω) atTop (𝓝 (X 1 ω))}
  obtain ⟨_,path,_,_,_,left⟩ := weak_dyadic_data sol one_pos
  rw [Real.toNNReal_one] at left
  have hs : ∀ᵐ ω ∂P, ω ∈ S := left.mono fun _ h => h.comp (approach hb.1 hb.2)
  have hm (n) : Measurable[G n] (X (whenPast b n)) := path.adapted _
  obtain ⟨C,hC,h⟩ := weak_on_subset (m := ⨆ n, G n) (S := S) (Y := X 1)
    (X := fun n => X (whenPast b n))
    (fun n => (hm n).mono (le_iSup (fun n => G n) n) le_rfl)
    (fun _ hw => hw) (many_two_borel j)
  exact ⟨C,hC,hs.mono fun ω hw => h ω hw⟩

/-- Conditional probability of a focused terminal event, at the actual
unscaled restart. The case s = 1 conditions on F 0. -/
theorem terminal_focus_probability (sol : BoundaryPower P F μ X u K α γ)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (x : ℝ) {U : Set FM} (meas : MeasurableSet U) :
    P[Theory14.StrictVisits.flag (X 1 ⁻¹' (focus s (powerIndex α γ) x ⁻¹' U)) | F (1-s).toNNReal] =ᵐ[P]
      fun w => (K 1 (focus s (powerIndex α γ) x (X (1-s).toNNReal w))).real U := by
  let k := powerIndex α γ
  obtain ⟨actual,path,_,_,tr,_⟩ := weak_dyadic_data sol one_pos
  let A := focus s k x ⁻¹' U
  let f : FM → ℝ := A.indicator (fun _ => 1)
  have ma : MeasurableSet A := focus_meas s k x meas
  have mf : Measurable f := measurable_const.indicator ma
  have mx : Measurable (X 1) := path.adapted.measurable
  have i : Integrable (fun w => f (X 1 w)) P :=
    (integrable_const (1:ℝ)).indicator (mx ma)
  have e : (1-s).toNNReal + s.toNNReal = 1 := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr hs.2) hs.1.le,sub_add_cancel,Real.toNNReal_one]
  have cp := kernelProjection (s := (1-s).toNNReal) path.adapted
    (tr s.toNNReal) mf (by rw [e]; exact i)
  rw [e] at cp
  refine cp.trans (ae_of_all _ fun w => ?_)
  have he := actual_scaling actual s s x hs.1 hs.1.le le_rfl (X (1-s).toNNReal w)
  rw [div_self hs.1.ne',Real.toNNReal_one] at he
  dsimp only
  rw [← he,map_measureReal_apply (focus_meas _ _ _) meas]
  exact integral_indicator_one ma

set_option maxHeartbeats 1800000 in
theorem many_probability_on_visit (sol : BoundaryPower P F μ X u K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j) ∧
      ∀ i a j : ℕ, ∀ᵐ w ∂P, w ∈ visitEvent (powerIndex α γ) b M X i a →
        c j ≤ P[Theory14.StrictVisits.flag (many (terminalBoundary X) j) | (past F hb.1 hb.2) i] w := by
  obtain ⟨actual,path,_⟩ := weak_dyadic_data sol one_pos
  have lower (j : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ ν ∈ lateBox M, d ≤ (K 1 ν).real (unitMany (j+1)) := by
    obtain ⟨d,hd,h,_⟩ := Theory08.actual_unit_many_witness actual rfl
      (SHEUnified.ZoomHits.event_access actual) (j+1) (Nat.succ_pos _) M hm
    exact ⟨d,hd,h⟩
  choose c hc good using lower
  refine ⟨c,hc,?_⟩
  intro i a j
  let s := b^i
  let k := powerIndex α γ
  let x := visitCenter b a
  let E := X 1 ⁻¹' (focus s k x ⁻¹' unitMany (j+1))
  let A := many (terminalBoundary X) j
  have mx : Measurable (X 1) := path.adapted.measurable
  have ix : Integrable (Theory14.StrictVisits.flag E) P :=
    (integrable_const (1:ℝ)).indicator (mx (focus_meas _ _ _ (many_unit_borel _)))
  have ia : Integrable (Theory14.StrictVisits.flag A) P := (integrable_const (1:ℝ)).indicator (mx (many_two_borel j))
  have hs : s ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hb.1 i,pow_le_one₀ hb.1.le hb.2.le⟩
  obtain ⟨f,_,hf⟩ := path.fixed 1 one_pos
  have cmp : Theory14.StrictVisits.flag E ≤ᵐ[P] Theory14.StrictVisits.flag A := by
    filter_upwards [hf] with w hw
    have sub : w ∈ E → w ∈ A := by
      intro h
      change ((j+1:ℕ) : ℕ∞) ≤ (lateBoundary (focus s k x (X 1 w)) ∩ Ioo (-1) 1).encard at h
      rw [focused_boundary_encard hs.1 k x (show X 1 w ∈ Shift.regularMeasures from ⟨f w,hw⟩)] at h
      exact h.trans (Set.encard_mono (inter_subset_inter (Subset.refl _) (visitCenter_inside hb i a)))
    unfold Theory14.StrictVisits.flag
    by_cases h : w ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (sub h)]
    · rw [indicator_of_notMem h]
      exact indicator_nonneg (fun _ _ => zero_le_one) w
  have eq := terminal_focus_probability sol hs x (show MeasurableSet (unitMany (j+1))
    from many_unit_borel _)
  have mono := condExp_mono (m := F (1-s).toNNReal) ix ia cmp
  filter_upwards [eq,mono] with w h e who
  exact (good j _ who).trans (h.symm.le.trans e)

set_option maxHeartbeats 1900000 in
theorem boundary_infinite_on_hit
    (sol : BoundaryPower P F (Theory11.SpectralCover.translated 0) X u K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) {r C : ℝ} (hr : r ∈ Icc (Real.sqrt b) 1)
    (hc : 0 ≤ C)
    (off : ∀ ν ∉ box Y Z M, act (transition K (powerIndex α γ) b) V ν ≤ b ^ (3/2:ℝ) * V ν)
    (growth : ∀ n : ℕ, ∀ ν, (act (transition K (powerIndex α γ) b))^[n] V ν ≤
      C * r^n * V ν) :
    ∀ᵐ w ∂P, w ∈ Cover11.hit (terminalBoundary X) (Icc (-1) 1) →
      (terminalBoundary X w ∩ Ioo (-2) 2).Infinite := by
  have actual := (weak_dyadic_data sol one_pos).1
  have heat := boundary_weak_heat sol (Theory11.SpectralCover.translated_ne 0)
  obtain ⟨D,hd,up⟩ := SHEUnified.ZoomHits.actual_upper actual
  have eq (i : ℕ) : (past F hb.1 hb.2) i = F (1-b^i).toNNReal := rfl
  obtain ⟨ha,freq⟩ := boundary_visits actual rfl heat eq hb hm hc hd.le hr off growth
    (fun ν => (up ν).1)
  obtain ⟨c,pos,low⟩ := many_probability_on_visit sol hb hm
  have each := conditional_hits_of_infinite ha (terminal_boundary_past_many sol hb) pos low
  filter_upwards [freq,each] with w hw he hit
  exact infinite_iff.mpr (he (Nat.frequently_atTop_iff_infinite.mp (hw hit)))

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_weak_heat
#print axioms Unified.Local17.Physical.boundary_weak_heat
#check @Unified.Local17.Physical.terminal_boundary_past_many
#print axioms Unified.Local17.Physical.terminal_boundary_past_many
#check @Unified.Local17.Physical.terminal_focus_probability
#print axioms Unified.Local17.Physical.terminal_focus_probability
#check @Unified.Local17.Physical.many_probability_on_visit
#print axioms Unified.Local17.Physical.many_probability_on_visit
#check @Unified.Local17.Physical.boundary_infinite_on_hit
#print axioms Unified.Local17.Physical.boundary_infinite_on_hit
