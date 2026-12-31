import L13BochnerPlane17
import PhysicalSources27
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

open AnyRank.Caps (asRow_meas)
variable {ρ ρ' : Ω → Plane → ℝ} {ξ : Plane → ℝ} {ν : Start Ω}

variable {R' : Source Ω}

abbrev Loc := ℝ≥0 × ℝ
variable {ζ : FiniteMeasure ℝ} {κ : FiniteMeasure Loc}

lemma atom_bound (A : Heat) (T : ℝ≥0) : ∃ M : ℝ, ∀ r z, ‖A.atom T r z‖ ≤ M := by
  obtain ⟨B,hB⟩ := Unified.Conv.atom_bdd T
  refine ⟨B,fun r z => le_trans ?_ (hB r z)⟩
  rw [Lp.norm_def,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
    (eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable (A.dom T r z))

lemma emit_meas (δ : Domain) (T : ℝ≥0) :
    Measurable (fun p : Loc × Plane => emit δ T p.1 p.2) := by
  have hm : Measurable (fun p : Loc × Plane => (p.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst.fst
  unfold emit
  exact Measurable.ite ((measurableSet_lt hm measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_const)) ((analyticKernel_joint δ).comp
      (((measurable_snd.fst.sub hm).prodMk measurable_fst.snd).prodMk measurable_snd.snd))
        measurable_const

lemma atom_rows (hδ : ValidDomain δ) (T : ℝ≥0) (κ : FiniteMeasure Loc) :
    ∀ᵐ p ∂(volume : Measure Plane),
      (∫ q : Loc, (stableHeat δ).atom T q.1 q.2 ∂κ.toMeasure) p =
        ∫ q : Loc, emit δ T q p ∂κ.toMeasure ∧
      Integrable (fun q => emit δ T q p) κ.toMeasure := by
  let u := fun q : Loc => (stableHeat δ).atom T q.1 q.2
  let j := fun p : Loc × Plane => emit δ T p.1 p.2
  obtain ⟨M,hM⟩ := atom_bound (stableHeat δ) T
  have hu : Integrable u κ.toMeasure :=
    Integrable.of_bound ((stableHeat δ).meas T).aestronglyMeasurable M
      (ae_of_all _ fun q => hM q.1 q.2)
  have he : ∀ᵐ q ∂κ.toMeasure, ⇑(u q) =ᵐ[volume] fun p => j (q,p) :=
    ae_of_all _ fun q => stable_atom_analytic δ hδ T q.1 q.2
  exact (plane_bochner (Φ:=j) hu (emit_meas δ T) he).and
    (plane_sections (Φ:=j) hu (emit_meas δ T) he)

lemma initial_rows (hδ : ValidDomain δ) (T : ℝ≥0)
    (hd : ∀ᵐ z ∂ζ.toMeasure, z ∈ spatialDomain δ) :
    ∀ᵐ p ∂Clock.spaceTime T, Group16Stop.initial (stableHeat δ) T (spatialDomain δ) ζ p =
       Spread.early hδ p ((0:ℝ≥0):Impulse.Time) ζ := by
  let u := fun z : ℝ => (stableHeat δ).atom T 0 z
  let j := fun p : ℝ × Plane => emit δ T (0,p.1) p.2
  have mu : Measurable u := ((stableHeat δ).meas T).comp
    (measurable_const.prodMk measurable_id)
  have mj : Measurable j := (emit_meas δ T).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  obtain ⟨M,hM⟩ := atom_bound (stableHeat δ) T
  have hu : Integrable u ζ.toMeasure :=
    Integrable.of_bound mu.aestronglyMeasurable M (ae_of_all _ fun z => hM 0 z)
  have he : ∀ᵐ z ∂ζ.toMeasure, ⇑(u z) =ᵐ[volume] fun p => j (z,p) :=
    ae_of_all _ fun z => stable_atom_analytic δ hδ T 0 z
  have hp : ∀ᵐ p ∂Clock.spaceTime T, p.1 ∈ Ioo (0:ℝ) (T:ℝ) := by
    rw [Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun r h => ae_of_all _ fun _ => h)
  filter_upwards [ae_mono (Unified.LinearInputs16.time_le T) (plane_bochner hu mj he),hp] with p hq hr
  unfold Group16Stop.initial
  rw [Measure.restrict_eq_self_of_ae_mem hd]
  have hlt : ((0:ℝ≥0):Impulse.Time) < (p.1.toNNReal:Impulse.Time) :=
    WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hr.1)
  change (∫ z, u z ∂ζ.toMeasure) p = _
  rw [hq]
  simp only [j,emit,NNReal.coe_zero,hr.1,hr.2,and_self,ite_true,Spread.early,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,hlt,Spread.run]
  rfl

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.initial_rows
