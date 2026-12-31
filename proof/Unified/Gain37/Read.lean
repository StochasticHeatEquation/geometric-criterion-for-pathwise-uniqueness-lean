import Unified.Gain37.Grid
import Unified.Gain37.Spectrum

/-! L02 R3, including both actual noise constructors. Its current
endpoints quantify over Type, so this specialization is universe zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Gain37
open ManyLog Local16 Local17.Physical
universe u
variable {α γ : ℝ} {w : Windows} {d : Data α γ}
    {e : Errors.{u} α γ w} {p : ℕ → Pair.{u} α γ}
set_option maxHeartbeats 1800000
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingTau_eq)
open Local16.Window05 (k massPower)
open DotTakeover.SampleUpper
open DotTakeover.Occupation (sampleTime piMass)
open DotTakeover.EarlyWindow (sampleTimes sampleCenters)

open DotTakeover.OrdinaryWindowActual (canonicalPowerKernel)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def ReadLimit (d : Data α γ) : Prop :=
  ∀ w : Windows, ∀ p : ℕ → Pair.{u} α γ, ∀ J : ℕ → ℝ, Sampling d p J →
    (∀ K : ℕ → Family, (∀ n, OnDriver (p n) (K n)) →
      ∀ᶠ i in atTop, Fees p (fun n => BothShort d w (K n) i)) →
    Tendsto (fun i => limsup (w.values d p i) atTop) atTop (𝓝 0)

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : ℝ}

theorem white_driver (D : ClockRoot.Driver P F a) (e : a = 2) :
    ∃ W : WhiteNoise P F, HEq D (ClockRoot.Driver.white W) := by
  cases D with
  | white W => exact ⟨W,HEq.rfl⟩
  | @marked δ N => exact (δ.property.2.ne e).elim

theorem marked_driver {δ : Stable.Index} (D : ClockRoot.Driver P F a) (e : a = δ.val) :
    ∃ N : Stable.MarkedPRM δ P F, HEq D (ClockRoot.Driver.marked N) := by
  cases D with
  | white W => exact (δ.property.2.ne e.symm).elim
  | @marked η N =>
    have eq : η = δ := Subtype.ext e
    subst η
    exact ⟨N,HEq.rfl⟩
end

theorem read_limit (d : Data α γ) (radius : Radius d.admissible d.ρ) :
    ReadLimit.{0} d := by
  obtain ⟨b,hb,rad⟩ := radius
  intro w p J hp fees
  rw [← ManySamples.SameEvent.values d w p]
  have ex : HitLimit27.Exhausts (fun n => (p n).coef) :=
    ⟨hp.offset,fun R _ => hp.exhausts R⟩
  have initial (n : ℕ) : (p n).base.toMeasure ≤ ((p n).base + (p n).inc).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  have ord (n : ℕ) : ∀ᵐ z ∂(p n).P, ∀ t,
      ((p n).Y t z).toMeasure ≤ ((p n).X t z).toMeasure :=
    (VisitPair.pair_of_paths (b:=(p n).coef) (p n).upper (p n).lower).ord
  have hc : 0 < w.c₀ := half_pos w.first_pos
  by_cases a : α = 2
  · subst α
    have drivers (n : ℕ) : ∃ W : WhiteNoise (p n).P (p n).F,
        (p n).input = ClockRoot.Driver.white W := by
      obtain ⟨W,eq⟩ := white_driver (a:=2) (p n).input rfl
      exact ⟨W,eq_of_heq eq⟩
    choose Wn hw using drivers
    have hx (n : ℕ) : SchemePath (ClockRoot.Driver.white (Wn n)) (p n).coef.scheme γ
        ((p n).base+(p n).inc) (p n).X (p n).x := by
      rw [← hw n]
      exact (p n).upper
    have hy (n : ℕ) : SchemePath (ClockRoot.Driver.white (Wn n)) (p n).coef.scheme γ
        (p n).base (p n).Y (p n).y := by
      rw [← hw n]
      exact (p n).lower
    let K := fun n => ordinaryRealizedKernel d.admissible
      (ClockRoot.Driver.white (Wn n)) (p n).coef
    have real (n : ℕ) : OnDriver (p n) (K n) := by
      unfold OnDriver
      rw [hw n]
      exact ordinary_realized_kernel _ _ _
    have both := (fees K real).mono fun _ hs => paper_both hs
    exact white_sample_upper_canonical_radius_short
      (Ωn:=fun n => (p n).Ω) (Pn:=fun n => (p n).P) (Fn:=fun n => (p n).F)
      (Xn:=fun n => (p n).X) (Yn:=fun n => (p n).Y)
      (un:=fun n => (p n).x) (wn:=fun n => (p n).y)
      (μn:=fun n => (p n).base+(p n).inc) (νn:=fun n => (p n).base)
      (Bn:=fun n => (p n).coef) (dn:=fun n => (p n).m) (kn:=J) (Wn:=Wn)
      ⟨d.admissible.lower,d.admissible.upper⟩ ⟨d.admissible.power,d.admissible.sub⟩
      ex hx hy initial ord (fun n => (p n).m_pos) (fun n => (p n).initial_mass)
      hp.mass hp.diverges d.G_pos hp.low w.D.toNNReal (four w) d.b d.σ d.ρ
      w.H w.c₀ w.C₀ w.C₁ w.R w.lap d.b_pos d.sigma_pos d.sigma_lt d.rho_lt
      d.room₁ d.room₂ w.H_large w.C₁_pos w.R_large w.lap_pos.le hc w.C₀_pos
      hb d.sigma_k rad (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  · let δ : Stable.Index := ⟨α,⟨d.admissible.lower,lt_of_le_of_ne d.admissible.upper a⟩⟩
    have drivers (n : ℕ) : ∃ W : Stable.MarkedPRM δ (p n).P (p n).F,
        (p n).input = ClockRoot.Driver.marked W := by
      obtain ⟨W,eq⟩ := marked_driver (a:=α) (δ:=δ) (p n).input rfl
      exact ⟨W,eq_of_heq eq⟩
    choose Dn hw using drivers
    have hx (n : ℕ) : SchemePath (ClockRoot.Driver.marked (Dn n)) (p n).coef.scheme γ
        ((p n).base+(p n).inc) (p n).X (p n).x := by
      rw [← hw n]
      exact (p n).upper
    have hy (n : ℕ) : SchemePath (ClockRoot.Driver.marked (Dn n)) (p n).coef.scheme γ
        (p n).base (p n).Y (p n).y := by
      rw [← hw n]
      exact (p n).lower
    let K := fun n => ordinaryRealizedKernel d.admissible
      (ClockRoot.Driver.marked (Dn n)) (p n).coef
    have real (n : ℕ) : OnDriver (p n) (K n) := by
      unfold OnDriver
      rw [hw n]
      exact ordinary_realized_kernel _ _ _
    have both := (fees K real).mono fun _ hs => paper_both hs
    exact marked_sample_upper_canonical_radius_short δ
      (Ωn:=fun n => (p n).Ω) (Pn:=fun n => (p n).P) (Fn:=fun n => (p n).F)
      (Xn:=fun n => (p n).X) (Yn:=fun n => (p n).Y)
      (un:=fun n => (p n).x) (wn:=fun n => (p n).y)
      (μn:=fun n => (p n).base+(p n).inc) (νn:=fun n => (p n).base)
      (Bn:=fun n => (p n).coef) (dn:=fun n => (p n).m) (kn:=J) (Dn:=Dn)
      ⟨d.admissible.lower,d.admissible.upper⟩ ⟨d.admissible.power,d.admissible.sub⟩
      ex hx hy initial ord (fun n => (p n).m_pos) (fun n => (p n).initial_mass)
      hp.mass hp.diverges d.G_pos hp.low w.D.toNNReal (four w) d.b d.σ d.ρ
      w.H w.c₀ w.C₀ w.C₁ w.R w.lap d.b_pos d.sigma_pos d.sigma_lt d.rho_lt
      d.room₁ d.room₂ w.H_large w.C₁_pos w.R_large w.lap_pos.le hc w.C₀_pos
      hb d.sigma_k rad (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

end Unified.Gain37
