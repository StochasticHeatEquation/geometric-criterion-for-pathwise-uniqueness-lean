import Actual.RawMeas
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open SheTheorem Metric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {Z : Ω → Space} {m : ℕ} {c : Node}

/-- An observation uses a rational rectangle ending at the lower time
edge of the next tile. It is independent of any version of the field. -/
def observe (m : ℕ) (c : Node) (e : Space) := coeff m c (realRead read e)

theorem observe_cont (hc : 2 ≤ c.1) (m : ℕ) : Continuous (observe m c) := by
  let S := Limit.past m c
  have hm : MeasurableSet S := measurableSet_closedBall
  let g := S.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm
  have hb (z) : ‖g z‖ ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [g,hz]
  have hs : S ⊆ Limit.strip (start m c) := by
    rw [Limit.strip,start_eq hc]
    exact earlier hc
  have ht := smear_cont coords.toL1Read (start m c).val_nonneg hg (ae_of_all _ hb)
  refine (continuous_const (y:=(volume.real S)⁻¹) |>.mul ht).congr fun e => ?_
  change _ * (∫ z, realRead read e z * g z ∂Clock.spaceTime (start m c)) = _
  have he : (fun z => realRead read e z * g z) = S.indicator (realRead read e) := by
    funext z
    by_cases hz : z ∈ S <;> simp [g,hz]
  rw [he,integral_indicator hm,on_strip,Measure.restrict_restrict_of_subset hs,
    observe,coeff,setAverage_eq,smul_eq_mul]

abbrev seen (Z : Ω → Space) (t : ℝ≥0) :=
  ⨆ m : ℕ, ⨆ c : Node, ⨆ (_ : 2 ≤ c.1), ⨆ (_ : start m c ≤ t),
    MeasurableSpace.comap (observe m c ∘ Z) inferInstance

def pastFilter (hZ : Measurable Z) : Filtration ℝ≥0 mΩ where
  seq := seen Z
  mono' := by
    intro s t h
    exact iSup_mono fun m => iSup_mono fun c => iSup_mono fun _ =>
      iSup_mono' fun hs => ⟨hs.trans h,le_rfl⟩
  le' := fun t => iSup_le fun m => iSup_le fun c => iSup_le fun hc => iSup_le fun _ =>
    ((observe_cont hc m).measurable.comp hZ).comap_le

theorem observe_adapted {hZ : Measurable Z} (h : pastFilter hZ ≤ F) (hc : 2 ≤ c.1) (m : ℕ) :
    Measurable[F (start m c)] (fun ω => observe m c (Z ω)) := by
  apply Measurable.of_comap_le
  refine le_trans ?_ (show pastFilter hZ (start m c) ≤ F (start m c) from h _)
  unfold pastFilter
  change _ ≤ seen Z _
  exact le_iSup_of_le m (le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le le_rfl le_rfl)))

def display (Z : Ω → Space) : Paths.Field Ω := fun t ω x =>
  (limsup (fun m => simple m m m (realRead read (Z ω)) (t,x)) atTop).toNNReal

theorem display_pred {hZ : Measurable Z} (h : pastFilter hZ ≤ F) :
    Paths.PredictableField F.predictable (display Z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let f := fun m (p : (ℝ≥0 × Ω) × ℝ) => simple m m m (realRead read (Z p.1.2)) (p.1.1,p.2)
  suffices ∀ m, Measurable (f m) from measurable_real_toNNReal.comp (Measurable.limsup this)
  intro m
  apply Finset.measurable_sum
  intro c hc
  let η := fun ω => observe m c (Z ω)
  have hp : PredictableField F (sample (fun ω => (tile m c).indicator (fun _ => η ω))) := by
    rw [sample_eq (fits hc).1]
    exact SpatialCell.predictable_field _ _ _ (observe_adapted h (fits hc).1 m)
  exact hp

end SHEClosed.Actual.PathSpace
