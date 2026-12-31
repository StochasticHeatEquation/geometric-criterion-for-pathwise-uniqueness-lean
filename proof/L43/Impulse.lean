import L43.Release
import Unified.Local20.CapPrior
import Unified.Theory10.InsertRelease
import SHEUnified.R2.FreeEmission

/-! A single predictable version of the pre-insertion field. No ordering of
the table, distinctness of times or requirement that a time be finite. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)

def spread (μ : FiniteMeasure ℝ) (r x : ℝ) := ∫ y, K (r,y) x ∂μ.toMeasure

def initial (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  spread K (ξ ω) p.1 p.2

def impulse (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (p : ℝ × ℝ) :=
  spread K μ (p.1 - r.untopA) p.2

def forcing (ξ : Ω → FiniteMeasure ℝ) (s : ℝ≥0) (ω : Ω) (x : ℝ) :=
  spread K (ξ ω) s x +
    ∑ i, if I.time i ω < (s : WithTop ℝ≥0) then impulse K (I.time i ω) (I.mass i ω) (s,x) else 0

def data (ξ : Ω → FiniteMeasure ℝ) := beforeInput I (initial K ξ) (impulse K)

theorem forcing_eq (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (ω : Ω) :
    slice (forcing I K ξ) ω =ᵐ[Clock.spaceTime T] data I K ξ ω := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  simp only [slice,forcing,data,beforeInput,initial,Real.coe_toNNReal _ hp.1.le,Prod.mk.eta]

include hk in
theorem spread_meas {Z : Type*} [MeasurableSpace Z] {r x : Z → ℝ} {ν : Z → FiniteMeasure ℝ}
    (hm : Measurable ν) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun z => spread K (ν z) (r z) (x z)) := by
  let hK : ∀ n, IsFiniteKernel (Local20.Window.clipKernel hm n) := Local20.Window.clipFinite hm
  have hh : Measurable (fun p : Z × ℝ => K (r p.1,p.2) (x p.1)) :=
    hk.comp (((hr.comp measurable_fst).prodMk measurable_snd).prodMk (hx.comp measurable_fst))
  apply measurable_of_tendsto_metrizable (fun n =>
    (hh.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Local20.Window.clipKernel hm n)).measurable)
  apply tendsto_pi_nhds.mpr
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [Local20.Window.clipEventually hm z] with n hn
  simp only [hn,spread]

theorem lift_zero (hξ : Measurable[F 0] ξ) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => ξ p.2) := by
  intro E hE
  have h1 := measurableSet_predictable_singleton_bot_prod (𝓕 := F) (hξ hE)
  have h2 := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) (hξ hE)
  convert h1.union h2 using 1
  ext p
  simp only [mem_preimage,mem_union,mem_prod,mem_singleton_iff,mem_Ioi]
  rcases lt_or_eq_of_le (bot_le : (0 : ℝ≥0) ≤ p.1) with h|h
  · change 0 < p.1 at h
    simp [h,h.ne']
  · simp [← h]

include hk in
theorem forcing_pred (hξ : Measurable[F 0] ξ) : PredictableField F (forcing I K ξ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => (p.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Picard.predictable_time (F := F))
  change Measurable (fun p : (ℝ≥0 × Ω) × ℝ => forcing I K ξ p.1.1 p.1.2 p.2)
  unfold forcing
  apply Measurable.add (spread_meas K hk ((lift_zero hξ).comp measurable_fst)
    (ht.comp measurable_fst) measurable_snd)
  apply Finset.measurable_fun_sum
  intro i _
  have hs : MeasurableSet {p : ℝ≥0 × Ω | I.time i p.2 < (p.1 : WithTop ℝ≥0)} := by
    simpa using Local20.Cap.after_event (I.stop i) (A := univ) MeasurableSet.univ
  have hr := Local20.Cap.after_read (I.stop i) (I.stop i).measurable.untopA (0:ℝ≥0)
  have hm := Local20.Cap.after_read (I.stop i) (I.known i) 0
  have hd := ht.sub (NNReal.continuous_coe.measurable.comp hr)
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      if I.time i p.1.2 < (p.1.1 : WithTop ℝ≥0) then
        spread K (if I.time i p.1.2 < (p.1.1 : WithTop ℝ≥0) then I.mass i p.1.2 else 0)
          ((p.1.1:ℝ) - (if I.time i p.1.2 < (p.1.1 : WithTop ℝ≥0) then
            (I.time i p.1.2).untopA else 0 : ℝ≥0)) p.2 else 0) :=
    Measurable.ite (measurable_fst (β := ℝ) hs)
      (spread_meas K hk (hm.comp measurable_fst) (hd.comp measurable_fst) measurable_snd)
      measurable_const
  convert h using 1
  funext p
  unfold impulse
  split_ifs <;> rfl

def freeK (q : ℝ × ℝ) (x : ℝ) := heatKernel q.1 (x-q.2)

theorem free_meas : Measurable (Function.uncurry freeK) := by
  unfold Function.uncurry freeK heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) ?_ measurable_const
  fun_prop

theorem free_atom (T s : ℝ≥0) (y : ℝ) :
    ⇑(freeHeat.atom T s y) =ᵐ[volume] Theory10.Window.slab freeK T (s,y) := by
  filter_upwards [Conv.atom_ae T s y] with p hp
  refine hp.trans ?_
  simp only [Theory10.Window.slab,Theory10.Window.lag,freeK]
  rw [← neg_sub y p.2,heatKernel_neg]

theorem killed_atom (T s : ℝ≥0) (y : ℝ) :
    ⇑((V.pathDensity Wiener Wiener_brownian).heat.atom T s y) =ᵐ[volume]
      Theory10.Window.slab (V.density Wiener) T (s,y) :=
  ((V.pathDensity Wiener Wiener_brownian).square T (s,y)).coeFn_toLp

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.forcing_pred
#print axioms Unified.Theory11.BandClosure.killed_atom
