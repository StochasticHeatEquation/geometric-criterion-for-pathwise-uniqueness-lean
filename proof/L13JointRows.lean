import L13ReadState
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

open Unified.Physical27
open OrderChain.Analytic (domProof op)
open Unified.LinearInputs16.Unique
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

variable {x x' : Ω → H} {g g' : Ω → ℝ → H} {y y' : Ω → Plane → ℝ}

variable {W : WhiteNoise P F} {Q : Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}

open OrderChain.Analytic (mask)
open AnyRank.Caps (Density HasVersion source_version)

variable {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}
    {K : Rows A}


open OrderChain.Borel (trunc trunc_meas trunc_le trunc_event trunc_mem row_limit)
open OrderChain.Spread (obs dual)
variable {s : ℝ≥0}

open AnyRank.Caps.Channel (Direct onWhite spatialProfile direct_at_time direct_space_time)
open OrderChain.Smooth (Frame)
variable {a : Frame} {c : ScalarField Ω} {X Y : ℝ≥0 → Ω → H}

namespace Bridge
open AnyRank.Caps (asRow Inputs RepresentsInput)
open AnyRank.Refinement (Ito Time)
open AnyRank (represents)
open OrderChain.Coordinate (inc slab)
open OrderChain.SpatialInput (project)
variable {U₀ : Set ℝ} {L₀ : ℝ}

variable {k : Fin a.width → Time P} {Z : Ω → H}

open AnyRank.Caps (ito_of_inputs asRow_eq)
open OrderChain.Smooth (frame strong)
open OrderChain.Analytic (mask_ae)
variable {w : ScalarField Ω}

open AnyRank.Caps (residual drift drift_eq noise_zero)

lemma fixed_joint (hd : KernelDom K) (u : H) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 => Spatial.heat hd p.1 p.2 u) := by
  have hm : Measurable (fun p : ((ℝ≥0 × ℝ≥0) × ℝ) × ℝ =>
      K.kernel (p.1.1.2,p.1.2) (p.1.1.1,p.2) * u p.2) :=
    (K.meas.comp (((NNReal.continuous_coe.measurable.comp measurable_fst.fst.snd).prodMk
      measurable_fst.snd).prodMk
      ((NNReal.continuous_coe.measurable.comp measurable_fst.fst.fst).prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  let g := fun (p : ℝ≥0 × ℝ≥0) y => if p.1 < p.2 then
    ∫ z, K.kernel (p.2,y) ((p.1:ℝ),z) * u z else u y
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt measurable_fst.fst measurable_fst.snd)
      (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  apply Spatial.from_rows (g:=g) hg
  intro p
  by_cases hs : p.1 < p.2
  · simp only [g,Spatial.heat,dite_eq_left hs,ite_eq_left hs]
    exact HeatStep.Kernel.formula _ _
  simp only [g,Spatial.heat,dite_eq_right hs,ite_eq_right hs]
  exact EventuallyEq.rfl

lemma op_meas (hδ : ValidDomain δ) {α : Type*} [MeasurableSpace α]
    {s t : α → ℝ≥0} {Y : α → H} (hs : Measurable s) (ht : Measurable t) (hY : Measurable Y) :
    Measurable (fun z => op hδ (s z) (t z) (Y z)) :=
  Spatial.varying (fun z => op hδ (s z) (t z))
    (fun u => (fixed_joint _ u).comp (hs.prodMk ht)) hY

theorem deterministic_meas (hδ : ValidDomain δ) (hx : StartData P F T hδ x d)
    (hg : DensityData P F T hδ g y) :
    Measurable (fun p : Ω × ℝ =>
      op hδ 0 p.2.toNNReal (x p.1) + drift hδ 0 p.2.toNNReal (g p.1)) := by
  apply Measurable.add
  · exact op_meas _ measurable_const (measurable_real_toNNReal.comp measurable_snd)
      ((hx.known.mono (F.le _) le_rfl).comp measurable_fst)
  let h := fun p : (Ω × ℝ) × ℝ =>
    if p.2 ∈ Ioc (0:ℝ) (p.1.2.toNNReal:ℝ) then
      op hδ p.2.toNNReal p.1.2.toNNReal (g p.1.1 p.2) else 0
  have hm : Measurable h := by
    apply Measurable.ite
    · exact (measurableSet_lt (show Measurable (fun _ : (Ω × ℝ) × ℝ => (0:ℝ)) from measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd
          (NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst.snd)))
    · exact op_meas hδ (measurable_real_toNNReal.comp measurable_snd)
        (measurable_real_toNNReal.comp measurable_fst.snd)
        (hg.measurable.comp (measurable_fst.fst.prodMk measurable_snd))
    exact measurable_const
  have he : (fun p : Ω × ℝ => drift hδ 0 p.2.toNNReal (g p.1)) =
      fun p => ∫ r, h (p,r) := by
    funext p
    rw [drift_eq,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    rw [NNReal.coe_zero]
    by_cases hr : r ∈ Ioc (0:ℝ) (p.2.toNNReal:ℝ)
    · rw [indicator_of_mem hr]
      unfold h
      exact (if_pos hr).symm
    rw [indicator_of_notMem hr]
    unfold h
    exact (if_neg hr).symm
  rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.deterministic_meas
