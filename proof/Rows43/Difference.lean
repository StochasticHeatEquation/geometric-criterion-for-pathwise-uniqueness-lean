import L43L17.Audit25
import L43L17.Pull25
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open Unified.Theory07.Killing (s_pos)
open Group17.StableArray (futureArray)
open scoped Classical
variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0} {A₀ : ℝ}

open scoped RealInnerProductSpace Unified.Conv
open Unified.Local16 (SchemePath)

open Unified.Tail
variable {M N : ℝ≥0 → Ω → Conv.Space}

theorem gap_jumps
    (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hi : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude reg.scheme γ U₀)) 0 T univ M)
    (hj : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude reg.scheme γ U₁)) 0 T univ N) :
    Tail.Jump Conv.basis D (drive (stableHeat none) T (ratio25 reg γ U₀ U₁)
      (Gate09.diff U₀ U₁)) 0 T (bandSet univ (Ioi 0)) (N-M) := by
  refine ⟨hj.1.sub hi.1, fun z => (hj.2.1 z).sub (hi.2.1 z),fun i => ?_⟩
  have h := (hj.2.2 i).sub (hi.2.2 i)
  simp only [Pi.sub_apply,inner_sub_right]
  convert h using 1
  funext p
  by_cases hp : p.2.1 ∈ Ioc (0:ℝ≥0) T
  · by_cases hz : 0 < p.2.2.2
    · simp [markedSlice,bandSet,hp,hz,component,drive,hp.1,ratio25_mul reg hγ hl,
        stableHeat,freeHeat,Conv.integrand]
      simp [Gate09.diff,sub_smul,inner_sub_right,sub_mul]
    simp [markedSlice,bandSet,hp,hz,max_eq_right (not_lt.mp hz)]
  simp [markedSlice,hp]

theorem heat_split (ξ η : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HeatStart.evolve (ξ + η) t x = HeatStart.evolve ξ t x + HeatStart.evolve η t x :=
  integral_add_measure (HeatStart.slice_integrable ξ ht x) (HeatStart.slice_integrable η ht x)

open Unified.Local20.Cap (map_box embedding embed)

theorem gap_horizon {ξ η : Ω → FiniteMeasure ℝ} (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable U₀)
    (hv : Paths.PredictableField F.predictable U₁)
    (hi : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude reg.scheme γ U₀)) 0 T univ M)
    (hj : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude reg.scheme γ U₁)) 0 T univ N)
    (hm : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime T, (U₀ p.1.toNNReal z p.2 : ℝ) =
      HeatStart.evolve (ξ z) p.1 p.2 + M T z p)
    (hn : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime T, (U₁ p.1.toNNReal z p.2 : ℝ) =
      HeatStart.evolve (ξ z + η z) p.1 p.2 + N T z p) :
    HorizonFull D (stableHeat none) T univ (ratio25 reg γ U₀ U₁) (Gate09.diff U₀ U₁)
      (givenField (T:=T) (F:=F) none η .empty) := by
  have dom : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
  have pos : ∀ᵐ p ∂Clock.spaceTime T, 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioc (0:ℝ) T) from measurableSet_Ioc))).mono
        fun _ h => h.1
  have eq : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      ((U₁ p.1.toNNReal z p.2 : ℝ) - (U₀ p.1.toNNReal z p.2 : ℝ)) =
        HeatStart.evolve (η z) p.1 p.2 + (N T z - M T z : Conv.Space) p := by
    filter_upwards [hm,hn] with z hm hn
    filter_upwards [hm,hn,pos,ae_mono dom (Lp.coeFn_sub (N T z) (M T z))] with p hi hj ht he
    rw [he,Pi.sub_apply,hi,hj,heat_split _ _ ht]
    ring
  refine ⟨Gate09.diff_pred (G:=F) hu hv,?_,N-M,gap_jumps hγ hl hi hj,?_⟩
  · filter_upwards [eq] with z hz
    have he : MemLp (fun p : ℝ × ℝ => (Gate09.diff U₀ U₁ p.1.toNNReal z p.2))
        2 (Clock.spaceTime T) := by
      apply ((Lp.memLp (Conv.init T (η z) + (N T z - M T z) : Conv.Space)).mono_measure dom).ae_eq
      filter_upwards [hz,Conv.init_ae T (η z),
        ae_mono dom (Lp.coeFn_add (Conv.init T (η z)) (N T z - M T z))] with p ep hi ha
      rw [ha,Pi.add_apply,hi]
      exact ep.symm
    rw [← map_box,embedding.memLp_map_measure_iff] at he
    simpa only [Function.comp_def,Unified.Local20.Cap.embed,Prod.map,id_eq,Real.toNNReal_coe,vecTest] using! he
  filter_upwards [eq] with z hz
  filter_upwards [hz] with p hp
  simpa only [givenField,free_start_kernel,Pi.sub_apply,Gate09.diff,slice] using hp

end DS5.RealRows.Same43