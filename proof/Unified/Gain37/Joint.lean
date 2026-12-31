import Unified.Gain37.Centers
import Unified.DotTakeover.JointSamplingReaders

/-! Consumption of the B106/L52 joint physical selection. Both the numerical
argument with the original profiles and the literal projection interface bind
the upper and lower sums to one and the same sequence p. No new sequence
is chosen inside either estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor.Many (OldCenterInput many_input)
open DotTakeover.JointSampling (SelectedShortRate sequence_for_window_and_short)
open VisitPair (FirstWindow SecondWindow)
open G23.Sampling (Profile)
universe u v
variable {α γ : ℝ}
set_option maxHeartbeats 1200000

def RawRate (d : Data α γ) (W : Windows) (p : ℕ → Pair.{0} α γ) : Prop :=
  SelectedShortRate d.admissible p W.D.toNNReal d.b W.R

/-- The interface supplied to the B106 projection author. Only the very
same p, the original coefficient sequence and short rates enter it. -/
def RawUpper (d : Data α γ) : Prop :=
  ∀ W : Windows, ∀ p : ℕ → Pair.{0} α γ,
    Sampling d p cap → RawRate d W p → Upper (W.values d p)

theorem joint_sequence (d : Data α γ) (W : Windows)
    (one : FirstWindow.{0} α γ W.H W.C₂ W.first W.C₀)
    (extra : ℕ → List Profile.{1}) (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{0} α γ, Sampling d p cap ∧ MaxSmall p ∧
      (∀ j, Small p (extra j)) ∧ RawRate d W p := by
  obtain ⟨p,hp,tail,paid,_,_,_,lit⟩ := sequence_for_window_and_short d W.H_large
    W.first_pos W.C₀_pos one W.D.toNNReal (four W) d.b_pos W.R_large extra
    (fun h => fail (lift_log d.admissible h))
  exact ⟨p,hp,tail,paid,lit⟩

theorem same_pair (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (W : Windows) (e : Errors.{0} α γ W)
    (one : FirstWindow.{0} α γ W.H W.C₂ W.first W.C₀)
    (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{0} α γ, Sampling d p cap ∧ MaxSmall p ∧
      (∀ N, Small p (e.many d N)) ∧ RawRate d W p ∧ Upper (W.values d p) := by
  obtain ⟨p,hp,tail,paid,lit⟩ := joint_sequence d W one (e.both d) fail
  have hm (N : ℕ) : Small p (e.many d N) :=
    (paid N).restrict (fun _ hx => List.mem_append.mpr (.inl hx))
  have hu (i : ℕ) : Small p (e.upper d i) :=
    (paid i).restrict (fun _ hx => List.mem_append.mpr (.inr hx))
  exact ⟨p,hp,tail,hm,lit,sample_upper d W e (radius_of_return d.admissible r)
    p cap hp (Eventually.of_forall hu)⟩

theorem common_table (d : Data α γ)
    (old : OldCenterInput.{0} d (lead d.admissible)) :
    ∃ W : Windows, FirstWindow.{0} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{0} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ e : Errors.{0} α γ W, ∃ c : ℝ, 0 < c ∧ Many d W e c := by
  obtain ⟨W,_,_,_,one,two,e,c,hc,_,m⟩ := choose_windows d (lead_pos d.admissible)
    (lead_short d.admissible) (many_input old) (ManySamples.two_visits_actual_L53 d.admissible)
  exact ⟨W,one,two,e,W.second*W.first*c,mul_pos (mul_pos W.second_pos W.first_pos) hc,m⟩

/-- No supplemental upper reader is needed. The two original upper profile
lists were paid by B106 through its arbitrary extra requests. -/
theorem joint_log (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (old : OldCenterInput.{0} d (lead d.admissible)) :
    LogGain.{u} α γ d.C d.G := by
  obtain ⟨W,one,_,e,c,hc,m⟩ := common_table d old
  by_contra fail
  obtain ⟨p,hp,tail,hm,_,upper⟩ := same_pair d r W e one fail
  exact incompatible (x:=W.values d p) hc
    (m.mono fun N h => h p cap hp tail (hm N)) upper

/-- Alternative use of a literal projection. Here we omit all upper profiles
from the arbitrary requests and use the two raw rates returned by B106. -/
theorem raw_log (d : Data α γ) (up : RawUpper d)
    (old : OldCenterInput.{0} d (lead d.admissible)) :
    LogGain.{u} α γ d.C d.G := by
  obtain ⟨W,one,_,e,c,hc,m⟩ := common_table d old
  by_contra fail
  obtain ⟨p,hp,tail,hm,lit⟩ := joint_sequence d W one (e.many d) fail
  exact incompatible (x:=W.values d p) hc
    (m.mono fun N h => h p cap hp tail (hm N)) (up W p hp lit)

end Unified.Gain37
