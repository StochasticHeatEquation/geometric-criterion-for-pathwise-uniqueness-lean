import Unified.Theory10.WindowSupport
import Unified.Theory10.Occupation

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Conv Unified.Couple.Lip Unified.Theory10.Window
open scoped Unified.Conv

theorem killed_density_outside
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W) (q : Lag) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ V.V → V.density W q x = 0 := by
  by_cases ht : 0 < q.1
  · have h : (∫⁻ x in V.Vᶜ, ‖V.density W q x‖ₑ) = 0 := by
      rw [← withDensity_apply _ V.opened.measurableSet.compl,
        V.density_law W bm q ht,V.exit_null W q]
    apply (ae_restrict_iff' V.opened.measurableSet.compl).mp
    filter_upwards [(lintegral_eq_zero_iff (V.density_row W q).eNorm).mp h] with x hx
    simpa using hx
  exact ae_of_all _ fun x _ => by simp [Unified.Theory10.Window.density,heatKernel,ht]

theorem killed_density_family
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f : α → Lag} (hf : Measurable f) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ V.V → ∀ᵐ y ∂μ, V.density W (f y) x = 0 := by
  have hm : MeasurableSet {p : α × ℝ | p.2 ∈ V.V ∨ V.density W (f p.1) p.2 = 0} :=
    (measurable_snd V.opened.measurableSet).union (measurableSet_eq_fun
      ((V.density_meas W).comp ((hf.comp measurable_fst).prodMk measurable_snd))
      measurable_const)
  have h : ∀ᵐ y ∂μ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ V.V ∨ V.density W (f y) x = 0 :=
    ae_of_all _ fun y => (killed_density_outside V W bm (f y)).mono fun _ hx =>
      or_iff_not_imp_left.mpr hx
  have hj := (Measure.ae_ae_comm (p := fun y x => x ∈ V.V ∨ V.density W (f y) x = 0) hm).mp h
  exact hj.mono fun _ hx hn => hx.mono fun _ hy => hy.resolve_left hn

theorem killed_mass_outside
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (μ : FiniteMeasure ℝ) (r : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ V.V → V.massFlow W μ r x = 0 := by
  filter_upwards [killed_density_family V W bm μ.toMeasure
    (f := fun y => (r,y)) (measurable_const.prodMk measurable_id)] with x hx hn
  unfold Unified.Theory10.Window.massFlow
  exact (integral_congr_ae (hx hn)).trans (integral_zero _ _)

theorem killed_source_outside
    {Ω : Type*} (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (q : Ω × ℝ≥0 × ℝ → ℝ) (ω : Ω) (r : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ V.V → V.source W q ω (r,x) = 0 := by
  letI := box_sigma r.toNNReal univ
  have hm : Measurable (fun z => lag z r) := by
    unfold lag
    fun_prop
  filter_upwards [killed_density_family V W bm (box r.toNNReal univ) hm] with x hx hn
  unfold Unified.Theory10.Window.source
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hx hn] with z hz
  exact (congrArg (q (ω,z) * ·) hz).trans (mul_zero _)

theorem killed_atom_outside
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (T s : ℝ≥0) (y : ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ∉ V.V →
      (V.pathDensity W bm).heat.atom T s y p = 0 := by
  have hm : Measurable (fun r => lag (s,y) r) := by
    unfold lag
    fun_prop
  have h : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ∈ V.V ∨
      V.density W (lag (s,y) p.1) p.2 = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (measurable_snd V.opened.measurableSet).union (measurableSet_eq_fun
        ((V.density_meas W).comp ((hm.comp measurable_fst).prodMk measurable_snd))
        measurable_const)
    exact ae_of_all _ fun r => (killed_density_outside V W bm (lag (s,y) r)).mono
      fun _ hx => or_iff_not_imp_left.mpr hx
  filter_upwards [h,((V.pathDensity W bm).square T (s,y)).coeFn_toLp] with p hp he hn
  change ((V.pathDensity W bm).atom T (s,y)) p = 0
  unfold KilledDensity.atom
  rw [he]
  change slab (V.density W) T (s,y) p = 0
  simp [slab,hp.resolve_left hn]

def outsidePart
    (V : Unified.Theory10.Window) (x : Space) : Space :=
  restrictL2 (show MeasurableSet (Prod.snd ⁻¹' V.Vᶜ : Set (ℝ × ℝ)) from
    measurable_snd V.opened.measurableSet.compl) x

theorem outside_part_ae
    (V : Unified.Theory10.Window) (x : Space) :
    ⇑(outsidePart V x) =ᵐ[volume] (Prod.snd ⁻¹' V.Vᶜ).indicator x := by
  exact restrictL2_ae (measurable_snd V.opened.measurableSet.compl) _

theorem outside_inner
    (V : Unified.Theory10.Window) (x y : Space) :
    ⟪outsidePart V x,y⟫ = ⟪x,outsidePart V y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [outside_part_ae V x,outside_part_ae V y] with p hx hy
  rw [hx,hy]
  by_cases hp : p ∈ (Prod.snd ⁻¹' V.Vᶜ : Set (ℝ × ℝ))
  · rw [indicator_of_mem hp,indicator_of_mem hp]
  rw [indicator_of_notMem hp,indicator_of_notMem hp,inner_zero_left,inner_zero_right]

theorem outside_killed_drive
    {Ω : Type*} (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) (x : Space) :
    ⟪outsidePart V x,drive (V.pathDensity W bm).heat T c u s ω y⟫ = 0 := by
  have e : outsidePart V ((V.pathDensity W bm).heat.atom T s y) = 0 := by
    apply Lp.ext
    filter_upwards [outside_part_ae V ((V.pathDensity W bm).heat.atom T s y),
      killed_atom_outside V W bm T s y,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))]
      with p hp he hz
    rw [hp,hz,Pi.zero_apply]
    by_cases h : p ∈ (Prod.snd ⁻¹' V.Vᶜ : Set (ℝ × ℝ))
    · rw [indicator_of_mem h,he h]
    exact indicator_of_notMem h _
  unfold drive
  split
  · rw [real_inner_smul_right,outside_inner,e,inner_zero_right,mul_zero]
  exact inner_zero_right _

theorem outside_killed_jump
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W) {T : ℝ≥0}
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    (hp : PredictableField F u) (hf : Square P T univ u)
    {X : ℝ≥0 → Ω → Space}
    (hx : Jump Conv.basis D (drive (V.pathDensity W bm).heat T c u) 0 T (bandSet U (Ioi 0)) X) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ∉ V.V → X T ω p = 0 := by
  let A := (V.pathDensity W bm).heat
  have coord (x : Space) : ∀ᵐ ω ∂P, ⟪outsidePart V x,X T ω⟫ = 0 := by
    have hs : MeasurableSet (bandSet U (Ioi 0)) := measurable_snd (hu.prod measurableSet_Ioi)
    have hi := hx.scalarize (drive_pred A hc hp T) hs
      (jump_clock hu hb a (drive_supp A hc T u) (drive_mem hu A hc hp hf le_rfl)) (outsidePart V x)
    have e : markedSlice (fun ω s y => ⟪outsidePart V x,drive A T c u s ω y⟫)
        0 T (bandSet U (Ioi 0)) = 0 := by
      ext z
      simp [markedSlice,A,outside_killed_drive V W bm]
    change Compensated D (markedSlice (fun ω s y => ⟪outsidePart V x,drive A T c u s ω y⟫)
      0 T (bandSet U (Ioi 0))) _ at hi
    rw [e] at hi
    filter_upwards [hi.unique (Compensated.zero D)] with ω h using h T
  filter_upwards [ae_all_iff.mpr fun i => coord (Conv.basis i)] with ω h
  have e : outsidePart V (X T ω) = 0 := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← outside_inner,
      h,inner_zero_right]
  have ht := outside_part_ae V (X T ω)
  rw [e] at ht
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp hz hn
  rw [hz,Pi.zero_apply,indicator_of_mem
    (show p ∈ (Prod.snd ⁻¹' V.Vᶜ : Set (ℝ × ℝ)) from hn)] at hp
  exact hp.symm

end SHEUnified.R2

