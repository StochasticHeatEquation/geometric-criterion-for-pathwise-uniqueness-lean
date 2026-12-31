import Unified.Hit27.HitNoise27
import Unified.Laplace30.Compact

/- Recovery is on the lifted filtration. The driver and recovered power
   solution below determine the same physical kernel as BoundaryPower.
   Only the one-time marginal is tested, so no evaluation map on a
   Skorokhod space or no-jump assumption at an atom is needed. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HitLimit27
open G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1400000
open scoped CompactlySupported
open Unified.Mild (Test Good weak_current_pair)
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (LocalField Averaged Tests second flat flat_good realized_tests
    realized_white stable_limit_ramps gaussian_recovery stable_recovery rampAt ramp_agrees
    ramp_good horizon_ibp residual_int residual_cont)
open SHEClosed.Actual.Limit
open SHEClosed.Actual.PathSpace (coords limit_rep)

open Unified.Mild (backward backward_good)
variable {a γ : ℝ} {μ : State} {ν : ℕ → State}
    {D : Type} [MeasurableSpace D] {r : ℕ → Run.{u} D} {l : Run.{u} D}

def MassLimit (r : ℕ → Run.{u} D) (q : Run.{u} D) (X : Paths.Process q.S.Ω) : Prop :=
  ∀ t : ℝ≥0, 0 < t →
    TendstoInDistribution (fun n ω => (((r n).X t ω).mass : ℝ)) atTop
      (fun ω => ((X t ω).mass : ℝ)) (fun n => (r n).S.P) q.S.P

def HasPowerMass (r : ℕ → Run.{u} D) (μ : State) (a γ : ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (q : Run.{u} D) (X : Paths.Process q.S.Ω) (K : ℝ≥0 → Kernel State State),
    StrictMono φ ∧ Theory15.BoundaryPower q.S.P q.S.ℱ μ X q.u K a γ ∧
      (∀ t, Measurable (X t)) ∧ MassLimit (r ∘ φ) q X

theorem varying_mass [TopologicalSpace D] [BorelSpace D] [PolishSpace D]
    {b : ℕ → Scheme a} {tiles : D → ArrayR} {m : ℝ → ℝ≥0∞ → ℝ≥0∞}
    {Hn : ∀ n, NoiseOf (r n)} {H : NoiseOf l} {X : Paths.Process l.S.Ω}
    (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hb : Toward b γ)
    (hn : ∀ n, SignalAt (b n) γ tiles m (r n) (Hn n))
    (hl : SignalAt (.power (α:=a)) γ tiles m l H)
    (hr : JointRaw r l) (h : Tendsto ν atTop (𝓝 μ))
    (hm : ∀ n, MassSignal (r n) (r n).X (ν n) (Hn n))
    (hm' : MassSignal l X μ H) : MassLimit r l X := by
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_ge t
  let g := backward t t (1 : ℝ →ᵇ ℝ)
  have hj : TendstoInDistribution (fun n => Hn n N g) atTop (H N g)
      (fun n => (r n).S.P) l.S.P :=
    (varying_joint hc hsmall ha hb hn hl hr N g (backward_good t t 1)).continuous_comp
      continuous_snd
  have hmass : Tendsto (fun n => ((ν n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) :=
    ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto μ).comp h
  have hpair : TendstoInDistribution (fun n ω => (Hn n N g ω,((ν n).mass : ℝ)))
      atTop (fun ω => (H N g ω,(μ.mass : ℝ))) (fun n => (r n).S.P) l.S.P := by
    apply graph_law hj (Y := fun n _ => ((ν n).mass : ℝ)) (Y' := fun _ => (μ.mass : ℝ))
      (fun _ => measurable_const.aemeasurable) measurable_const.aemeasurable
    intro ε he η hη
    refine ⟨fun _ => (μ.mass : ℝ),continuous_const,?_,?_⟩
    · filter_upwards [Metric.tendsto_nhds.mp hmass ε he] with n hn'
      rw [Real.dist_eq] at hn'
      simp [not_lt_of_ge hn'.le]
    · simp [not_lt_of_ge he.le]
  have hs := hpair.continuous_comp
    (show Continuous (fun z : ℝ × ℝ => z.2 + z.1) from continuous_snd.add continuous_fst)
  refine hs.congr ?_ ?_
  · intro n
    filter_upwards [hm n t ht N hN] with ω hω
    exact hω.symm
  · filter_upwards [hm' t ht N hN] with ω hω
    exact hω.symm

theorem white_limit {c : ℕ → Regular 2} {r : ℕ → Run.{u} WhiteData}
    (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, White (c n) γ (ν n) (r n))
    (hb : Toward (fun n => (c n).val) γ) : HasPowerMass r μ 2 γ := by
  obtain ⟨φ,q,hφ,⟨hv,W,hW⟩,hr⟩ := varying_white h hs
  have ha := admissible (white_input (hs 0))
  obtain ⟨w,_⟩ := realized_white W (.power (α:=2)) ha.power ha.sub hv.1 hv.2
  choose Hn hn hm hav using fun n => white_pre (hs (φ n))
  have hl := white_at (b := .power) ha hv hW w
  have he := varying_average (r := r ∘ φ) (Hn := Hn) whiteTiles_cont white_small'
    ha (hb.subseq hφ) hn hl hr (h.comp hφ.tendsto_atTop) hav
  obtain ⟨X,hX,_,hw⟩ := gaussian_recovery ha.power ha.sub hv.1 hv.2 w he
  have hp : Series.WhitePath W .power γ μ X q.u := ⟨⟨ha.power,ha.sub⟩,hX,hw⟩
  have weak := Series.white_power_path hp
  refine ⟨φ,q,X,Shift.whiteKernel.{u} weak.admissible,hφ,Or.inl ⟨W,weak,rfl,rfl⟩,
    fun t => (hX.adapted t).mono (q.S.ℱ.le _) le_rfl,?_⟩
  exact varying_mass (Hn := Hn) whiteTiles_cont white_small' ha (hb.subseq hφ)
    hn hl hr (h.comp hφ.tendsto_atTop) hm (white_mass_signal (q := q) hp w)

theorem marked_limit {α : Stable.Index} {c : ℕ → Regular α.val}
    {r : ℕ → Run.{u} MarkedData}
    (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, Marked α (c n) γ (ν n) (r n))
    (hb : Toward (fun n => (c n).val) γ) : HasPowerMass r μ α.val γ := by
  obtain ⟨φ,q,hφ,⟨hv,J,hJ⟩,hr⟩ := varying_marked h hs
  have ha := admissible (marked_input (hs 0))
  obtain ⟨I,hI,_⟩ := stable_limit_ramps J (.power (α:=α.val)) ha.power ha.sub hv.1 hv.2
  let H : NoiseOf q := fun t g => I g t
  have hH : StableAt .power γ q J H := hI
  choose Hn hn hm hav using fun n => marked_pre (hs (φ n))
  have hl := marked_at ha hv hJ hH
  have he := varying_average (r := r ∘ φ) (Hn := Hn) markedTiles_cont (jump_small α)
    ha (hb.subseq hφ) hn hl hr (h.comp hφ.tendsto_atTop) hav
  obtain ⟨X,hX,_,hw⟩ := stable_recovery ha.power ha.sub hv.1 hv.2 hH he
  have hp : Series.MarkedPath J .power γ μ X q.u := ⟨⟨ha.power,ha.sub⟩,hX,hw⟩
  have weak := Series.marked_power_path hp
  refine ⟨φ,q,X,Shift.jumpKernel.{u} (b := α) weak.admissible,hφ,
    Or.inr ⟨α,J,weak,rfl,rfl⟩,fun t => (hX.adapted t).mono (q.S.ℱ.le _) le_rfl,?_⟩
  exact varying_mass (Hn := Hn) markedTiles_cont (jump_small α) ha (hb.subseq hφ)
    hn hl hr (h.comp hφ.tendsto_atTop) hm (marked_mass_signal (q := q) hp hH)

end HitLimit27
