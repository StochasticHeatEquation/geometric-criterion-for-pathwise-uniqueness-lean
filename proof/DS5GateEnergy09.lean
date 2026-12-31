import DS5GateBefore09
import Unified.Local16.StrongChoose
import Unified.Local20.SignedWhiteMild14
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

def lowerPath (W : WhiteNoise P G) (f : Reader WhiteData) (g : Ω → State) :=
  fun t z => solution f (g z) (Couple.whiteCode W z) t

def upperPath (W : WhiteNoise P G) (f : Reader WhiteData) (g : Ω → State) :=
  translated W g (solution f) rect

theorem readers_energy (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (hg : Measurable[G 0] g) :
    ∀ᵐ z ∂P, ∀ n : ℕ,
      MemLp (slice (diff (leftDensity (lowerPath W f g)) (leftDensity (upperPath W f g))) z)
        2 (Clock.spaceTime n) := by
  let ν := P.map g
  let : IsProbabilityMeasure ν := map_probability (hg.mono (G.le 0) le_rfl)
  have ma := cad_meas W ν rep.measurable
  have energy : ∀ᵐ z ∂law W ν, readCad W ν f z ∈ energyPaths := by
    apply up W ν (ma energyPaths_meas)
    refine ae_of_all _ fun μ => ?_
    have h := realize_white W μ (b:=whole hp) (admissible hγ) rep
    have ms : Measurable (onInput f μ (whiteRecord W)) :=
      rep.measurable.comp (measurable_const.prodMk (white_meas W))
    exact support_of_solution (b:=whole hp) (d:=.white W) (γ:=γ) h
      (MeasurePreserving.id P) ms (ae_of_all _ fun _ _ => rfl)
  have hi := initial_indep W hg
  have a := (input_mp W ν hg rfl hi).quasiMeasurePreserving.ae energy
  have b := (readPlus_qmp W ν hg rfl hi (unitCell rect)).ae energy
  unfold upperPath
  rw [translated_eq W ν]
  filter_upwards [a,b] with z hz hz' n
  exact (hz'.2 n).sub (hz.2 n)

def gap (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) :=
  diff (amplitude a.scheme γ u) (amplitude a.scheme γ v)

theorem diff_pred (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v) : Tail.Pred G (diff u v) :=
  Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real

theorem gap_pred (a : Fixed 2) (γ : ℝ) (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v) : Tail.Pred G (gap a γ u v) :=
  diff_pred (G:=G) (amplitude_pred a.scheme γ hu) (amplitude_pred a.scheme γ hv)

theorem gap_clock (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (he : ∀ᵐ z ∂P, MemLp (slice (diff u v) z) 2 (Clock.spaceTime 1)) :
    ∀ᵐ z ∂P, Tail.clock 2 0 1 (gap a γ u v) z ≠ ∞ := by
  filter_upwards [he] with z hz
  have hm := slice_meas (gap_pred a γ hu hv) z
  have hn : MemLp (slice (gap a γ u v) z) 2 (Clock.spaceTime 1) := by
    refine hz.of_le_mul (c:=a.lip γ) hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact amplitude_lip (u:=v) (v:=u) a hγ hl p.1.toNNReal z p.2
  have hf := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable).mp hn
  rw [Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable] at hf
  simpa only [Tail.clock,NNReal.coe_zero,ENNReal.toReal_ofNat,Couple.Lip.slice] using hf.ne

#print axioms readers_energy
#print axioms diff_pred
#print axioms gap_pred
#print axioms gap_clock
end DS5.Gate09
