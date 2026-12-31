import L13GraphScalar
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

lemma by_tests {α : Type*} {l : Filter α} [CountableInterFilter l]
    {A B : α → H} {p : α → Prop}
    (h : ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      ∀ h₂ : MemLp f 2 volume,
        ∀ᶠ x in l, p x → ⟪h₂.toLp _, A x⟫ = ⟪h₂.toLp _, B x⟫) :
    ∀ᶠ x in l, p x → A x = B x := by
  have hh (n : ℕ) (i : Fin (frame n).width) :
      ∀ᶠ x in l, p x → ⟪(frame n).v i,A x⟫ = ⟪(frame n).v i,B x⟫ := by
    obtain ⟨C,_,hc⟩ := (frame n).uniform
    have he : ((frame n).mem i).toLp _ = (frame n).v i :=
      Lp.ext (((frame n).mem i).coeFn_toLp.trans ((frame n).rep i).symm)
    simpa only [he] using h _ C ((frame n).meas i)
      (fun z => by simpa only [Real.norm_eq_abs] using hc i z) ((frame n).mem i)
  filter_upwards [eventually_countable_forall.mpr fun n =>
    eventually_countable_forall.mpr (hh n)] with x hx hp
  apply tendsto_nhds_unique (strong (A x))
  refine (strong (B x)).congr' (Eventually.of_forall fun n => ?_)
  simp only [(frame n).expansion]
  exact Finset.sum_congr rfl fun i _ => by rw [hx n i hp]

def canon (v : ScalarField Ω) (t : ℝ≥0) (ω : Ω) := asRow (v t ω)

lemma canon_meas (hv : PredictableField F v) :
    Measurable (fun p : Ω × ℝ => canon v p.2.toNNReal p.1) := by
  have h : Tail.Pred F v := hv
  apply AnyRank.Caps.asRow_meas (v:=fun p : Ω × ℝ => v p.2.toNNReal p.1)
  exact h.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

lemma canon_rep (hv : Group16Stop.FieldL2 P F T v) : represents P T (canon v) v := by
  have hp : Tail.Pred F v := hv.pred
  let V := fun p : (Ω × ℝ) × ℝ => v p.1.2.toNNReal p.1.1 p.2
  have hm : Measurable V := hp.meas.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hb : MeasurableSet {p : Ω × ℝ | ∫⁻ y, ‖V (p,y) ^ 2‖ₑ < ∞} :=
    measurableSet_lt ((hm.pow_const 2).enorm.lintegral_prod_right') measurable_const
  have he (p : Ω × ℝ) : MemLp (v p.2.toNNReal p.1) 2 volume ↔
      ∫⁻ y, ‖V (p,y) ^ 2‖ₑ < ∞ := by
    have h : Measurable (v p.2.toNNReal p.1) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
    exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2,fun hh =>
      ⟨(h.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr hh⟩⟩
  have hl : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      ∫⁻ y, ‖V ((ω,r),y) ^ 2‖ₑ < ∞ := by
    apply (Measure.ae_ae_comm (p:=fun ω r => ∫⁻ y, ‖V ((ω,r),y) ^ 2‖ₑ < ∞) hb).mp
    filter_upwards [hv.mem] with ω hw
    filter_upwards [SpatialInput.rows_ae hp hw] with r hr
    exact (he (ω,r)).mp hr
  filter_upwards [hl] with r hr
  filter_upwards [hr] with ω hw
  have hf := (he (ω,r)).mpr hw
  rw [canon,asRow,dite_eq_left hf]
  exact hf.coeFn_toLp

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.by_tests
#print axioms OrderChain.StabilityB.Bridge.canon_rep
