import L13Support
import L13JointRows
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

lemma masked_pathwise (B : Integral P F T) (ha : ScalarAdapted B) (hδ : ValidDomain δ)
    (hb : Multiplier F (spatialDomain δ) b L)
    (hx : StartData P F T hδ x d) (hg : DensityData P F T hδ g y)
    (hv : Driven B (spatialDomain δ) (stableHeat δ) b v (fun ω p => d ω p + y ω p)) :
    let Z := Past.field B (stableHeat δ) b v
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      mask δ (op hδ 0 r.toNNReal (x ω) + drift hδ 0 r.toNNReal (g ω) + canon Z r.toNNReal ω)
        = canon (onD (spatialDomain δ) v) r.toNNReal ω := by
  intro Z
  have hZ : Group16Stop.FieldL2 P F T Z := Past.field_maps B (stableHeat δ) b v hb hv.1 ha
  have hd := spatialDomain_meas δ
  filter_upwards [hx.representative,hg.representative,hv.2,hZ.mem,
    Past.field_eq B (stableHeat δ) b v hb hv.1] with ω hx' hg' he hm hz
  rw [strip_eq hd,ae_restrict_iff' (measurable_snd hd)] at he
  filter_upwards [hx'.2,hg'.2,Measure.ae_ae_of_ae_prod he,
    Measure.ae_ae_of_ae_prod hz,SpatialInput.rows_ae (show Tail.Pred F Z from hZ.pred) hm,
    ae_restrict_mem measurableSet_Ioc] with r hr hr' ha' hz' hu ht
  let X₁ := op hδ 0 r.toNNReal (x ω)
  let X₂ := drift hδ 0 r.toNNReal (g ω)
  let X₃ := canon Z r.toNNReal ω
  have h₂ : ⇑X₂ =ᵐ[volume] (fun z => y ω (r,z)) := by
    unfold X₂ AnyRank.Caps.drift
    rw [Real.coe_toNNReal r ht.1.le]
    exact hr'
  have h₃ : ⇑X₃ =ᵐ[volume] Z r.toNNReal ω := by
    rw [show X₃ = _ from asRow_eq hu.coeFn_toLp]
    exact hu.coeFn_toLp
  symm
  apply asRow_eq
  filter_upwards [mask_ae δ (X₁ + X₂ + X₃),Lp.coeFn_add (X₁+X₂) X₃,
      Lp.coeFn_add X₁ X₂,hr,h₂,h₃,ha',hz'] with z h1 h2 h3 hd' hy' hv' he' hz''
  rw [h1,onD]
  by_cases ha : z ∈ spatialDomain δ
  · rw [indicator_of_mem ha,indicator_of_mem ha,h2,Pi.add_apply,h3,Pi.add_apply,
      hd',hy',hv']
    exact (congrArg (fun q => d ω (r,z) + y ω (r,z) + q) hz'').trans (he' ha).symm
  rw [indicator_of_notMem ha,indicator_of_notMem ha]

lemma masked_rows (B : Integral P F T) (ha : ScalarAdapted B) (hδ : ValidDomain δ)
    (hb : Multiplier F (spatialDomain δ) b L)
    (hx : StartData P F T hδ x d) (hg : DensityData P F T hδ g y)
    (hv : Driven B (spatialDomain δ) (stableHeat δ) b v (fun ω p => d ω p + y ω p)) :
    let Z := Past.field B (stableHeat δ) b v
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      mask δ (op hδ 0 r.toNNReal (x ω) + drift hδ 0 r.toNNReal (g ω) + canon Z r.toNNReal ω)
        = canon (onD (spatialDomain δ) v) r.toNNReal ω := by
  intro Z
  have hZ : Group16Stop.FieldL2 P F T Z := Past.field_maps B (stableHeat δ) b v hb hv.1 ha
  have hm := (mask δ).continuous.measurable.comp
    ((deterministic_meas hδ hx hg).add (canon_meas hZ.pred))
  have hu := canon_meas (domain_maps (spatialDomain_meas δ) hv.1).pred
  exact (Measure.ae_ae_comm (p:=fun ω (r : ℝ) =>
      mask δ (op hδ 0 r.toNNReal (x ω) + drift hδ 0 r.toNNReal (g ω) + canon Z r.toNNReal ω)
        = canon (onD (spatialDomain δ) v) r.toNNReal ω)
      (measurableSet_eq_fun hm hu)).mp (masked_pathwise B ha hδ hb hx hg hv)

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.masked_rows
