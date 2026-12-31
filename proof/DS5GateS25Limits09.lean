import DS5GateS25Read09
import Actual.Fixed
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
open Unified.Theory10 Unified.Couple.Lip
open scoped RealInnerProductSpace
variable {v : Paths.Field Ω} {Y : Paths.Process Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open SHEClosed.Actual.Tight.Series (measure_order_closed)
open SHEClosed.Actual (jump_left drift_left)
open SHEClosed.Joint SHEClosed.Conditional
open scoped CompactlySupported

theorem no_fixed_edit (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    {T : ℝ≥0} (ht : 0 < T) :
    ∀ᵐ z ∂P, Tendsto (fun s => X s z) (𝓝[<] T) (𝓝 (X T z)) := by
  have test (φ : ℝ → ℝ) (hp : IsTest φ) :
      ∀ᵐ z ∂P, Tendsto (fun s => pair (X s z) φ) (𝓝[<] T) (𝓝 (pair (X T z) φ)) := by
    obtain ⟨I,hi,he⟩ := sol.equation φ hp
    filter_upwards [he,jump_left hi ht] with z hw hl
    rw [(hw.2 T).2.2.2]
    exact (((drift_left (hw.2 T).2.2.1).const_mul _).const_add _ |>.add hl).congr fun s =>
      (hw.2 s).2.2.2.symm
  obtain ⟨φ,hφ,hd⟩ := smooth_dense
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  filter_upwards [sol.data.cadlag,ae_all_iff.mpr fun n =>
    test (φ n) ⟨hd n,(φ n).hasCompactSupport⟩] with ω hw he
  obtain ⟨ν,hν⟩ := hw.tendsto_nhdsLT T
  have hh : ν = X T ω := hφ.separates _ _ fun n =>
    tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν
      (φ n).toBoundedContinuousFunction) (he n)
  exact hh ▸ hν

theorem good_times {H : ℝ≥0 → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), H r.toNNReal)
    (a b : ℝ≥0) (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, H t := by
  have ne := isOpen_Ioo.measure_pos volume
    (nonempty_Ioo.mpr (NNReal.coe_lt_coe.mpr hab))
  obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne.ne'
    (ae_restrict_of_ae_restrict_of_subset (show Ioo (a:ℝ) b ⊆ Ioc 0 1 from
      fun _ h => ⟨lt_of_le_of_lt a.val_nonneg h.1,h.2.le.trans (by exact_mod_cast hb)⟩) h)
  have h0 := (lt_of_le_of_lt a.val_nonneg hx.1).le
  exact ⟨_,⟨NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ h0]; exact hx.1),
    NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ h0]; exact hx.2)⟩,hx'⟩

theorem cadlag_order {X Y : ℝ≥0 → State} (hx : IsCadlag X) (hy : IsCadlag Y)
    (hl : Tendsto X (𝓝[<] 1) (𝓝 (X 1))) (hr : Tendsto Y (𝓝[<] 1) (𝓝 (Y 1)))
    (h : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1),
      (X r.toNNReal).toMeasure ≤ (Y r.toNNReal).toMeasure) :
    ∀ t ≤ (1:ℝ≥0), (X t).toMeasure ≤ (Y t).toMeasure := by
  intro t ht
  let G := {p : State × State | p.1.toMeasure ≤ p.2.toMeasure}
  have hc : IsClosed G := measure_order_closed
  have d := good_times (H:=fun t => (X t).toMeasure ≤ (Y t).toMeasure) h
  rcases ht.eq_or_lt with rfl | hlt
  · by_contra hn
    have near := (hl.prodMk_nhds hr) (hc.isOpen_compl.mem_nhds (show (X 1,Y 1) ∈ Gᶜ from hn))
    obtain ⟨b,hb,hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0:ℝ≥0) < 1 by norm_num)).mp near
    obtain ⟨t,ht,he⟩ := d b 1 hb le_rfl
    exact hsub ht he
  by_contra hn
  have near := ((hx.isRightContinuous t).tendsto.prodMk_nhds (hy.isRightContinuous t).tendsto)
    (hc.isOpen_compl.mem_nhds (show (X t,Y t) ∈ Gᶜ from hn))
  obtain ⟨b,hb,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).mp near
  obtain ⟨x,hx,he⟩ := d t (min b 1) (lt_min hb hlt) (min_le_right ..)
  exact hsub ⟨hx.1,(lt_min_iff.mp hx.2).1⟩ he


theorem jump_path_order (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    (sh : Raise D ε θ)
    (ord : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1, u p.1.toNNReal z p.2 ≤ u p.1.toNNReal (θ z) p.2) :
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (X t (θ z)).toMeasure := by
  have l := sol.data
  have r := shifted_random a sol sh
  have endT := no_fixed_edit a sol zero_lt_one
  filter_upwards [ord,l.cadlag,r.cadlag,Measure.ae_ae_of_ae_prod l.leftDensity,
    Measure.ae_ae_of_ae_prod r.leftDensity,endT,sh.map.ae endT] with z h hx hy hl hr f k
  apply cadlag_order hx hy f k
  rw [Clock.spaceTime,NNReal.coe_one] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h,ae_restrict_of_ae (Mild.current_eq_left hx),
    ae_restrict_of_ae (Mild.current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hl,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hr] with s hs ex ey ux vy
  change X s.toNNReal z = _ at ex
  change X s.toNNReal (θ z) = _ at ey
  rw [ex,ey,ux,vy]
  exact withDensity_mono (hs.mono fun y hh => ENNReal.coe_le_coe.mpr hh)

#print axioms no_fixed_edit
#print axioms good_times
#print axioms cadlag_order
#print axioms jump_path_order
end DS5.Gate09
