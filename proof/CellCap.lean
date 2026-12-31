import CellDecode
import Unified.Theory11.FlowMap

/-! The double limit works on a Borel set of full PRM law, so Mecke can
transport the whole construction, including the chosen subsequences. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory11
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {S : Finset ℤ} {M : Model S} {α : Index}
    {R : ℝ} {T u : ℝ≥0} {ν ρ : Measure Point}

theorem measurable_limit {A : Type*} [MeasurableSpace A]
    {f : ℕ → A → State S} {g : A → State S}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {y | Tendsto (fun n => f n y) atTop (𝓝 (g y))} := by
  have he : {y | Tendsto (fun n => f n y) atTop (𝓝 (g y))} =
      {y | Tendsto (fun n => ‖f n y - g y‖) atTop (𝓝 0)} :=
    Set.ext (fun _ => tendsto_iff_norm_sub_tendsto_zero)
  rw [he]
  exact measurableSet_tendsto (𝓝 (0:ℝ)) (f:=fun n y => ‖f n y - g y‖)
    (fun n => ((hf n).sub hg).norm)

variable (L : Scheme M α R T) (x : State S)

def capGood (u : ℝ≥0) : Set (Measure Point) :=
  {ν | ∀ n, counts L u n ν ∈ wordOK S u} ∩
    {ν | Tendsto (fun n => query L x u n ν) atTop (𝓝 (capMap L (x,ν) u))}

theorem capGood_meas (u : ℝ≥0) : MeasurableSet (capGood L x u) := by
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    exact MeasurableSet.iInter (fun n => counts_measurable L u n (wordOK_meas S u))
  · exact measurable_limit (query_meas L x u)
      (((measurable_pi_apply u).comp (capMap_measurable L)).comp
        (measurable_const.prodMk measurable_id))

theorem capGood_full (N : MarkedPRM α P F) (hu : u ≤ T) :
    ∀ᵐ ω ∂P, N.N ω ∈ capGood L x u := by
  classical
  obtain ⟨H⟩ := histories L N
  obtain ⟨X,hX⟩ := strong_exists H (a:=fun _ => x) measurable_const (integrable_const _)
  obtain ⟨V,hv,happrox⟩ := hX.approx
  filter_upwards [happrox.uniform,ae_all_iff.mpr fun n => (hv n).follows,
    ae_all_iff.mpr fun n => (H n).good,capMap_eq hX.read,decode_history H]
    with ω hw hf hg he hd
  constructor
  · intro n
    obtain ⟨B,hS,hr⟩ := hg n
    have hm := recorded_before hr (s:=0) (t:=u) bot_le
    have ht := recorded_strict hm
    refine ⟨before u ((H n).L ω),⟨ht.1,(ordered_bounds ht.2.2).2⟩,?_⟩
    funext C
    have hh := sample_hit (L.q.pos n) (sample_before hS hu) hm α C
    rw [hit_pos] at hh
    simp only [hit,counts,hh]
  · change Tendsto _ atTop (𝓝 (capMap L (x,N.N ω) u))
    simp only [he,min_eq_right hu]
    refine (hw.tendsto_at (mem_Iic.mpr hu)).congr' ?_
    filter_upwards with n
    obtain ⟨B,l,hs,hr,hf'⟩ := hf n
    obtain ⟨R,hs',hr'⟩ := hg n
    rw [record_unique hs hr hs' hr'] at hf'
    have hrn := readPath_eq (compensation_nonneg α (L.q.pos n)) (L.solves n)
      (recorded_strict hr').2.2 hf' (by simp) u ⟨u.val_nonneg,hu⟩
    rw [query,hd u hu n]
    symm
    apply (causal M (L.arc n) u ((H n).L ω) 0 x).trans
    simpa only [realPath,Real.toNNReal_coe,NNReal.coe_zero] using hrn

theorem capGood_mono (hu : u ≤ T) (h : ν ≤ ρ) (hν : ν ∈ capGood L x u)
    (hρ : ρ ∈ capGood L x u) : capMap L (x,ν) u ≤ capMap L (x,ρ) u := by
  apply le_of_tendsto_of_tendsto hν.2 hρ.2
  exact Eventually.of_forall (fun n => query_mono L x hu n h (hν.1 n) (hρ.1 n))

end DotCM.Cells
#print axioms DotCM.Cells.capGood_mono
#print axioms DotCM.Cells.capGood_full
