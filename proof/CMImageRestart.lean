import CMImageCut
import CMGaussianFull

/-! The original array solution and its image. At the left cut both
solutions have exactly the same state. At the right cut their future
array, including the realization on the original space, is the same. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}

def atState (r : Strong.Reader WhiteData) (μ : Strong.State) (t : ℝ≥0) (a : WhiteData) :=
  (r (μ,a)).val t

theorem state_known (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) :
    Measurable[arrayPast W s] (atState r μ s) := by
  have hm : Measurable (atState r μ s) :=
    (measurable_pi_apply s).comp
      (measurable_subtypeVal.comp (hr.measurable.comp (measurable_const.prodMk measurable_id)))
  have x := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
  have ha := Strong.white_adapted (b:=whole hξ) x s
  exact fun _ hs => ⟨hm hs,ha hs⟩

theorem couple_restart (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (B : NoiseSet) (hB : 0 < volume.real B.carrier) (t : ℝ≥0) :
    ∃ g : WhiteData → WhiteData, Measurable g ∧
      Strong.futureWhite W t =ᵐ[P] g ∘ whiteRecord W ∧
      ∀ᵐ a ∂P.map (whiteRecord W),
        Strong.tail t (r (μ,a)) = r (atState r μ t a,g a) ∧
        Strong.tail t (r (μ,edit B a)) = r (atState r μ t (edit B a),g (edit B a)) := by
  have x := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
  have mp := (Strong.white_original (b:=whole hξ) x hr).1
  obtain ⟨g,mg,hg,he⟩ :=
    Strong.white_family_restart.{w} (b:=whole hξ) (admissible hγ) hr t
  have h := he μ
  rw [← mp.map_eq] at h
  exact ⟨g,mg,hg W,h.and ((edit_qmp W B hB).ae h)⟩

theorem same_future (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (B : NoiseSet) (hB : 0 < volume.real B.carrier) (t : ℝ≥0)
    (ht : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)) :
    ∃ g : WhiteData → WhiteData, Measurable g ∧
      Strong.futureWhite W t =ᵐ[P] g ∘ whiteRecord W ∧
      ∀ᵐ a ∂P.map (whiteRecord W),
        g (edit B a) = g a ∧
        Strong.tail t (r (μ,a)) = r (atState r μ t a,g a) ∧
        Strong.tail t (r (μ,edit B a)) = r (atState r μ t (edit B a),g a) := by
  obtain ⟨g,mg,hg,h⟩ := couple_restart W hξ hγ hr μ B hB t
  refine ⟨g,mg,hg,?_⟩
  filter_upwards [h,edit_future W B t ht mg hg] with a ha he
  exact ⟨he,ha.1,by rw [ha.2,he]⟩

abbrev newWhite (s : ℝ≥0) :=
  Shift.randomWhite W (τ:=fun _ => s) (Strong.at_stop F s)

def initialAt (r : Strong.Reader WhiteData) (μ : Strong.State) (s : ℝ≥0) : Ω → Strong.State :=
  atState r μ s ∘ whiteRecord W

theorem start_meas (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) :
    Measurable[Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s) 0] (initialAt W r μ s) :=
  (Strong.white_evolution (b:=whole hξ)
    (Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr) s).data.initial_measurable

set_option maxHeartbeats 1750000 in
theorem from_same_start (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1) :
    let V := newWhite W s
    let g := initialAt W r μ s
    let U := translated V g (solution r) (atCut B hs)
    ∀ᵐ ω ∂P, atState r μ s (edit B (whiteRecord W ω)) = g ω ∧
      ∀ u, atState r μ (s+u) (whiteRecord W ω) =
              solution r (g ω) (Couple.whiteCode V ω) u ∧
        atState r μ (s+u) (edit B (whiteRecord W ω)) = U u ω := by
  letI := Strong.Stamp.state_polish
  obtain ⟨g,mg,hg,h⟩ := couple_restart W hξ hγ hr μ B hB s
  have hx := weight_fixed W B hs (state_known W hξ hγ hr μ s)
  have hv := (Strong.white_record_shift W s).trans hg
  filter_upwards [hv,ae_of_ae_map (white_meas W).aemeasurable
    (h.and (hx.and (edit_at_cut W B hs mg hg)))] with ω hω ha
  let a := whiteRecord W ω
  change whiteRecord (newWhite W s) ω = g a at hω
  have he : Strong.tail s (r (μ,edit B a)) =
      r (atState r μ s a,edit (atCut B hs) (whiteRecord (newWhite W s) ω)) := by
    rw [hω,ha.1.2,ha.2.1,ha.2.2]
  refine ⟨ha.2.1,fun u => ?_⟩
  constructor
  · have e := congrArg (fun x : Strong.Cad => x.val u) ha.1.1
    rw [← hω] at e
    exact e
  · rw [edit_input (newWhite W s) (atCut B hs) ω] at he
    exact congrArg (fun x : Strong.Cad => x.val u) he

end DotCM.Mix
#check @DotCM.Mix.state_known
#print axioms DotCM.Mix.state_known
#check @DotCM.Mix.couple_restart
#print axioms DotCM.Mix.couple_restart
#check @DotCM.Mix.same_future
#print axioms DotCM.Mix.same_future
#check @DotCM.Mix.start_meas
#print axioms DotCM.Mix.start_meas
#check @DotCM.Mix.from_same_start
#print axioms DotCM.Mix.from_same_start
