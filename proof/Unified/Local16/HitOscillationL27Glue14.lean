import Unified.Local16.HitOscillationConditional14
import Unified.Hit27.HitWhole27
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {X Y : Paths.Process Ω} {α γ : ℝ}

theorem paperGrid_eta_eq (g : PaperGrid) : g.η = (g.q:ℝ)^g.bStar := rfl
theorem paperGrid_tau_eq (g : PaperGrid) : (g.τ:ℝ) = Unified.Hit27.lag g.q := samplingTau_eq g.q
theorem paperGrid_power_eq (α γ : ℝ) : k α γ = Unified.Local17.Physical.powerIndex α γ := rfl

theorem L27_event_eq (g : PaperGrid) (x R : ℝ) :
    Unified.Hit27.event (X g.T) x R g.q g.bStar =
      (low X g.T (outerBall x R g.q) (g.η^2))ᶜ := by
  have hr : (3/4:ℝ)*R*Real.sqrt (g.q:ℝ) = 3*R*Real.sqrt (g.q:ℝ)/4 := by ring
  ext w
  simp only [Unified.Hit27.event,low,obs,outerBall,Measure.real,mem_setOf_eq,mem_compl_iff,
    not_le,paperGrid_eta_eq,hr]

theorem L27_mass_eq (μ : FiniteMeasure ℝ) : Unified.Laplace30.mass μ = (μ.mass:ℝ) := by
  exact Unified.Laplace30.mass_eq μ

/-- The actual L27 hit tail applies to every deterministic cut, as a constant
stopping time. Integrate its conditional indicator only on the original past
first-good-hit event S. This is precisely the ordinary bound needed before
the likelihood factor on the complement of the log-oscillation event. -/
theorem paperGrid_tail_from_L27 (g : PaperGrid) (x R H0 c0 C0 C1 A C M err : ℝ)
    (hx : Adapted F X)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (herr : 0 ≤ err)
    (hTail : ∀ {σ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F σ),
      Unified.Hit27.HitTail P X (g.v (massPower α γ)) g.T hs x R g.q g.bStar
        (k α γ) (massPower α γ) C C1 M err) :
    let v := g.v (massPower α γ)
    let H := g.H α γ X Y x R H0 c0 C0 C1 A
    ∀ i S, MeasurableSet[F (v i)] S → S ⊆ first H i ∩ goodMass X Y (v i) g.η →
      P (S ∩ (low X g.T (outerBall x R g.q) (g.η^2))ᶜ) ≤
        ENNReal.ofReal (Unified.Hit27.leading C C1*g.η*(g.τ:ℝ)^(-massPower α γ)+
          Unified.Hit27.remainder g.bStar (M+1) (C1+1)*(g.q:ℝ)^M+err) * P S := by
  intro v H i S hS hSB
  let σ : Ω → WithTop ℝ≥0 := fun _ => (v i : ℝ≥0)
  let hs : IsStoppingTime F σ := isStoppingTime_const F (v i)
  let E := (low X g.T (outerBall x R g.q) (g.η^2))ᶜ
  let p := Unified.Hit27.leading C C1*g.η*(g.τ:ℝ)^(-massPower α γ)+
    Unified.Hit27.remainder g.bStar (M+1) (C1+1)*(g.q:ℝ)^M+err
  have hE : MeasurableSet E := F.le _ _ ((low_meas hx Metric.isOpen_ball.measurableSet).compl)
  have hp : 0 ≤ p := by
    unfold p Unified.Hit27.leading Unified.Hit27.remainder Unified.Hit27.outsideRate
    have hg := Unified.Hit27.gap_pos
    have hη : 0 ≤ g.η := Real.rpow_nonneg g.q.coe_nonneg _
    positivity
  have he : Unified.Hit27.flag (X g.T) x R g.q g.bStar = E.indicator (fun _ => (1:ℝ)) := by
    unfold Unified.Hit27.flag E
    rw [L27_event_eq g x R]
  have hslice := Unified.Hit27.stopped_slice (P:=P) hs (v i)
    (Unified.Hit27.flag (X g.T) x R g.q g.bStar)
  have hslice' : P[Unified.Hit27.flag (X g.T) x R g.q g.bStar | hs.measurableSpace] =ᵐ[P]
      P[Unified.Hit27.flag (X g.T) x R g.q g.bStar | F (v i)] := by
    simpa only [σ,Set.setOf_true,Measure.restrict_univ,eq_self] using hslice
  apply event_measure_le_of_conditional hS hE hp
  filter_upwards [ae_restrict_of_ae (hTail hs),ae_restrict_of_ae hslice',
    ae_restrict_of_ae ho,ae_restrict_mem (F.le _ _ hS)] with ω hω hsω hoω hw
  obtain ⟨hG₁,hG₂,hMass⟩ := first_good_on_S g x R H0 c0 C0 C1 A i hSB hw
  have hbound := hω i rfl (Y (v i) ω) (hoω (v i))
    (by exact hG₁) (by exact hG₂)
    (by simpa only [L27_mass_eq,massDifference,paperGrid_eta_eq,v] using hMass)
  rw [hsω,he,← paperGrid_eta_eq,← paperGrid_tau_eq] at hbound
  exact hbound

#print axioms L27_event_eq
#print axioms L27_mass_eq
#print axioms paperGrid_tail_from_L27
end SHEG14.FirstHit
