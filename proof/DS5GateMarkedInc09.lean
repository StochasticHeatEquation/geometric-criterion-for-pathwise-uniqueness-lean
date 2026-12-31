import DS5GateMarkedPrefix09
import DS5GateInc09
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

open SHEUnified.Group19
open Topology
theorem freeze_cadlag {f : ℝ≥0 → State} (h : IsCadlag f) :
    IsCadlag (fun t => f (min t 1)) := by
  constructor
  · intro t
    change Tendsto (fun s => f (min s 1)) (𝓝[>] t) (𝓝 (f (min t 1)))
    rcases lt_or_ge t 1 with ht|ht
    · rw [min_eq_left ht.le]
      refine (h.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [(gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
      rw [min_eq_left hs.le]
    rw [min_eq_right ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [min_eq_right (ht.trans (le_of_lt hs))]
  intro t
  rcases lt_or_ge 1 t with ht|ht
  · refine ⟨f 1,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
    rw [min_eq_right hs.le]
  obtain ⟨x,hx⟩ := h.tendsto_nhdsLT t
  refine ⟨x,hx.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [min_eq_left ((le_of_lt hs).trans ht)]

theorem inc_jump (l : Shift.RandomPaths P F i.val g X u)
    (r : Shift.RandomPaths P F i.val g Y v)
    (ho : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (Y t z).toMeasure) :
    Adapted F (inc X Y) ∧ (∀ᵐ z ∂P, IsCadlag (fun t => inc X Y t z)) ∧
    (∀ᵐ z ∂P, inc X Y 0 z = 0) ∧
    (∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + inc X Y t z) := by
  have ord : ∀ᵐ z ∂P, ∀ t, (freezeAt X t z).toMeasure ≤ (freezeAt Y t z).toMeasure :=
    ho.mono fun _ h t => h _ (min_le_right t 1)
  have eq : ∀ᵐ z ∂P, ∀ t, freezeAt Y t z = freezeAt X t z + inc X Y t z := by
    filter_upwards [ord] with z hz t
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le (hz t)).symm
  refine ⟨gap_adapted (freeze_adapted r.adapted) (freeze_adapted l.adapted) ord,?_,?_,?_⟩
  · filter_upwards [l.cadlag,r.cadlag,eq] with z hx hy e
    exact gap_cadlag (freeze_cadlag hy) (freeze_cadlag hx) e
  · filter_upwards [eq,l.initial,r.initial] with z e h₁ h₂
    have h := e 0
    simp only [freezeAt,min_eq_left (show (0:ℝ≥0) ≤ 1 from zero_le_one),h₁,h₂] at h
    exact gap_cancel (h.symm.trans (add_zero _).symm)
  filter_upwards [eq] with z e t ht
  simpa only [freezeAt,min_eq_left ht] using e t

theorem inc_jump_left (l : Shift.RandomPaths P F i.val g X u)
    (r : Shift.RandomPaths P F i.val g Y v)
    (ho : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (Y t z).toMeasure) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
      (Function.leftLim (fun t => inc X Y t p.1) p.2.toNNReal).toMeasure =
        Paths.densityMeasure (gapDensity v u p.2.toNNReal p.1) ∧
      ∀ᵐ y ∂volume, u p.2.toNNReal p.1 y ≤ v p.2.toNNReal p.1 y := by
  obtain ⟨_,hc,_,split⟩ := inc_jump l r ho
  have le : P.prod (volume.restrict (Ioc (0:ℝ) 1)) ≤ P.prod (volume.restrict (Ioi 0)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set _ Ioc_subset_Ioi_self)
  filter_upwards [l.leftDensity.filter_mono (ae_mono le),r.leftDensity.filter_mono (ae_mono le),
    Measure.quasiMeasurePreserving_fst.ae l.cadlag,Measure.quasiMeasurePreserving_fst.ae r.cadlag,
    Measure.quasiMeasurePreserving_fst.ae hc,Measure.quasiMeasurePreserving_fst.ae split,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p a b x y d e ht
  have : (𝓝[<] p.2.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,Real.toNNReal_pos.mpr ht.1⟩
  have h : Function.leftLim (fun t => Y t p.1) p.2.toNNReal =
      Function.leftLim (fun t => X t p.1) p.2.toNNReal +
      Function.leftLim (fun t => inc X Y t p.1) p.2.toNNReal := by
    refine tendsto_nhds_unique (y.tendsto_nhdsLT_leftLim _)
      (((x.tendsto_nhdsLT_leftLim _).add (d.tendsto_nhdsLT_leftLim _)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (e _ ((le_of_lt ht').trans (Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2)))).symm
  obtain ⟨a',b'⟩ := gap_density_split (gap_section r.predictable _ _) (gap_section l.predictable _ _) h b a
  refine ⟨a',?_⟩
  filter_upwards [b'] with y hy
  rw [hy]
  exact le_add_of_nonneg_right bot_le

#print axioms freeze_cadlag
#print axioms inc_jump
#print axioms inc_jump_left
end DS5.Gate09
