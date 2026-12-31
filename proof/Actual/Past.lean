import Actual.Transport
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Metric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable {E : Type*} {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : Ω → E} {idx : Record} {A : Ω → ArrayR}

def represents (P : Measure Ω) (read : E → ℝ≥0 → ℝ → ℝ≥0) (X : Ω → E)
    (v : Paths.Field Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    read (X ω) t.toNNReal =ᵐ[volume] v t.toNNReal ω

def slices (v : Paths.Field Ω) (ω : Ω) (s : ℝ≥0) := v s ω

def sample (f : Ω → Plane → ℝ) (s : ℝ≥0) (ω : Ω) (x : ℝ) := f ω (s,x)

def start (m : ℕ) (c : Node) := (edge m c.1).toNNReal
def stop (m : ℕ) (c : Node) := (edge m (c.1+1)).toNNReal

def cell (m : ℕ) (c : Node) : SpatialCell :=
  ⟨Ioc (edge m c.2) (edge m (c.2+1)),measurableSet_Ioc,by simp [Real.volume_Ioc]⟩

theorem start_le (m : ℕ) (c : Node) : start m c ≤ stop m c :=
  Real.toNNReal_mono (edge_mono m (by omega : c.1 < c.1+1)).le

theorem stop_le (hc : c ∈ grid N K m) : stop m c ≤ N :=
  Real.toNNReal_le_iff_le_coe.mpr (by simpa using (fits hc).2.1)

theorem start_eq (hc : 2 ≤ c.1) : (start m c : ℝ) = edge m c.1 := by
  rw [start,Real.coe_toNNReal]
  exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ c.1)) (by positivity)

theorem stop_eq (hc : 2 ≤ c.1) : (stop m c : ℝ) = edge m (c.1+1) := by
  rw [stop,Real.coe_toNNReal]
  exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ c.1+1)) (by positivity)

theorem tile_eq (hc : 2 ≤ c.1) (s : ℝ≥0) (y : ℝ) :
    ((s:ℝ),y) ∈ tile m c ↔ s ∈ Ioc (start m c) (stop m c) ∧ y ∈ (cell m c).carrier := by
  rw [tile,mem_prod,mem_Ioc,← start_eq hc,← stop_eq hc,NNReal.coe_lt_coe,NNReal.coe_le_coe]
  rfl

omit mΩ in
theorem sample_eq (hc : 2 ≤ c.1) (η : Ω → ℝ) :
    sample (fun ω => (tile m c).indicator (fun _ => η ω)) =
      (cell m c).field (start m c) (stop m c) η := by
  funext s ω x
  by_cases ht : s ∈ Ioc (start m c) (stop m c) <;>
    by_cases hy : x ∈ (cell m c).carrier <;>
      simp only [sample,SpatialCell.field,indicator,tile_eq hc,ht,hy] <;> simp

theorem field_pred (hv : Paths.PredictableField F.predictable v) (b : Scheme a)
    (γ : ℝ) (hg : Good g) (k : ℕ) :
    PredictableField F (sample (part b γ g (slices v) k)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) := (Picard.predictable_time (F:=F)).comp (measurable_fst (β:=ℝ))
  simp only [PredictableField,sample,part,slices,Real.toNNReal_coe]
  exact (hg.1.comp (ht.prodMk measurable_snd)).mul (clip_meas b γ k measurable_snd hu)

theorem past_meas (hv : Paths.PredictableField F.predictable v)
    (b : Scheme a) (γ : ℝ) (hg : Good g) (K : ℕ) (hc : 2 ≤ c.1) (m : ℕ) :
    Measurable[F (start m c)] (fun ω => coeff m c (part b γ g (slices v) K ω)) := by
  let t := start m c
  let : MeasurableSpace Ω := F t
  let p : ℝ → Iic t := fun s => ⟨min s.toNNReal t,min_le_right s.toNNReal t⟩
  have hp : Measurable p := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hm : Measurable (fun z : Ω × Plane => v (p z.2.1).val z.1 z.2.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
    exact hu.comp (((measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp
      ((hp.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have htime : Measurable (fun z : Ω × Plane => (z.2.1.toNNReal,z.2.2)) := by fun_prop
  have h := ((hg.1.comp htime).mul (clip_meas b γ K (measurable_snd.comp measurable_snd) hm))
    |>.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (past m c))
  simp only [coeff,setAverage_eq,smul_eq_mul]
  apply measurable_const.mul
  convert h.measurable using 1
  ext ω
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have ht : z.1.toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by rw [show (t:ℝ) = _ from start_eq hc];exact (earlier hc hz).1.2)
  simp [p,min_eq_left ht,part,slices]

theorem represent_box [TopologicalSpace E] (hr : Coords read)
    (hx : represents P read X v) (hv : Paths.PredictableField F.predictable v)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, read (X ω) z.1.toNNReal z.2 = v z.1.toNNReal ω z.2 := by
  filter_upwards [hx] with ω hw
  have hm : Measurable (fun z : Plane => v z.1.toNNReal ω z.2) :=
    (SHEClosed.Weighted.field_measurable F hv).comp (measurable_const.prodMk measurable_id)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hr.borel _) hm)).mpr
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hw)
end SHEClosed.Actual.Limit
