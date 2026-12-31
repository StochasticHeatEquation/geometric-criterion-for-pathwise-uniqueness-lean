import Unified.DotTakeover.Survival.G19BDrift
import Unified.DotTakeover.Survival.G19BSource

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open Unified.Local18 Unified.Shift Unified.Shift.Endpoint Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup
open scoped NNReal ENNReal Topology BoundedContinuousFunction Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {f : Probe} {t r R k l d C : ℝ} {n : ℕ} {J A : Set ℝ}

variable {U Z : Paths.Process Ω} {x z : Paths.Field Ω} {α j : ℝ} {ν δ : FM}

def effective (j : ℝ) (u z : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => mix j (u t w y + z t w y) (u t w y)

def amplitude (α j : ℝ) (u z : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => rootAmp α j (u t w y) (z t w y)

theorem effective_pred (pu : Paths.PredictableField F.predictable u)
    (pz : Paths.PredictableField F.predictable z) (j : ℝ) :
    Paths.PredictableField F.predictable (effective j u z) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := pu
  have b : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => z p.1.1 p.1.2 p.2) := pz
  exact mix_meas (a.add b) a j

theorem amplitude_pred (pu : Paths.PredictableField F.predictable u)
    (pz : Paths.PredictableField F.predictable z) (α j : ℝ) :
    Paths.PredictableField F.predictable (amplitude α j u z) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := pu
  have b : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => z p.1.1 p.1.2 p.2) := pz
  exact amp_meas a b α j

theorem field_ambient (pu : Paths.PredictableField F.predictable u) :
    Measurable (fun p : (ℝ × Ω) × ℝ => u p.1.1.toNNReal p.1.2 p.2) := by
  have m : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono pu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact m.comp ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd)

structure DensityNow (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (U : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  pred : Paths.PredictableField F.predictable u
  now : ∀ T : ℝ≥0, ∀ᵐ w ∂P, ∀ᵐ s ∂times T,
    (U s.toNNReal w).toMeasure = Paths.densityMeasure (u s.toNNReal w)

theorem lower_density (hu : RandomPaths P F α (fun _ => ν) U u) : DensityNow P F U u :=
  ⟨hu.predictable,hu.current_density⟩

theorem zero_density (P : Measure Ω) (F : Filtration ℝ≥0 m) :
    DensityNow P F (0 : Paths.Process Ω) (0 : Paths.Field Ω) := by
  refine ⟨?_, fun T => ae_of_all _ fun w => ae_of_all _ fun s => ?_⟩
  · unfold Paths.PredictableField
    simp only [Pi.zero_apply]
    exact measurable_const
  simp [Paths.densityMeasure]

theorem add_density (hx : DensityNow P F X x) (hu : DensityNow P F U u)
    (hz : DensityNow P F Z z) (e : ∀ᵐ w ∂P, ∀ r, X r w = U r w + Z r w) (T : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ᵐ s ∂times T, ∀ᵐ y ∂volume,
      x s.toNNReal w y = u s.toNNReal w y + z s.toNNReal w y := by
  filter_upwards [hx.now T,hu.now T,hz.now T,e] with w ax au az he
  filter_upwards [ax,au,az] with s ex eu ez
  exact density_sum (field_section hx.pred _ _) (field_section hu.pred _ _)
    (field_section hz.pred _ _)
    (by rw [he s.toNNReal,FiniteMeasure.toMeasure_add]) ex eu ez

theorem add_density_joint (hx : DensityNow P F X x) (hu : DensityNow P F U u)
    (hz : DensityNow P F Z z) (e : ∀ᵐ w ∂P, ∀ r, X r w = U r w + Z r w) (T : ℝ≥0) :
    ∀ᵐ q ∂(joint P T).prod volume,
      x q.1.1.toNNReal q.1.2 q.2 = u q.1.1.toNNReal q.1.2 q.2 + z q.1.1.toNNReal q.1.2 q.2 :=
  reorder_ae (measurableSet_eq_fun (field_ambient hx.pred)
    ((field_ambient hu.pred).add (field_ambient hz.pred))) (add_density hx hu hz e T)

theorem mixed_clock (h : Evolution p P F (fun _ => μ) X x)
    (hu : DensityNow P F U u) (hz : DensityNow P F Z z)
    (e : ∀ᵐ w ∂P, ∀ r, X r w = U r w + Z r w) :
    ∀ᵐ w ∂P, ∀ T, (∫⁻ q, Clock.power (amplitude p.a p.j u z) p.a w q ∂Clock.spaceTime T) < ∞ := by
  exact clock_domination (x := x) (u := u) (z := z) (zero_lt_one.trans_le p.ha) p.hj
    (field_ambient h.paths.predictable) ((field_ambient hu.pred).add (field_ambient hz.pred))
    (add_density (lower_density h.paths) hu hz e) h.clock

theorem effective_mass (hx : DensityNow P F X x) (hu : DensityNow P F U u)
    (hz : DensityNow P F Z z) (e : ∀ᵐ w ∂P, ∀ r, X r w = U r w + Z r w)
    (hj : 1 ≤ j) (T : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ᵐ s ∂times T, ∀ A : Set ℝ, MeasurableSet A →
      (Z s.toNNReal w).toMeasure.real A ≤ ∫ y in A, (effective j u z s.toNNReal w y : ℝ) := by
  filter_upwards [hx.now T,hu.now T,e,add_density hx hu hz e T] with w ax au he a
  filter_upwards [ax,au,a] with s ex eu eq A mA
  have split : (X s.toNNReal w).toMeasure = (U s.toNNReal w).toMeasure + (Z s.toNNReal w).toMeasure := by
    rw [he,FiniteMeasure.toMeasure_add]
  refine (mix_charge hj (field_section hx.pred _ _) (field_section hu.pred _ _) split ex eu mA).trans_eq ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae eq] with y hy
  simp only [effective,hy]

theorem transfer_tilt (ha : 0 < α) (hj : 1 ≤ j)
    (ht : TiltEquation P F Z (amplitude α j u z) α α) :
    TiltEquation P F Z (effective j u z) α j := by
  have e (f : Probe) (r : ℝ) (t : ℝ≥0) :
      tilt Z (effective j u z) α j f r t = tilt Z (amplitude α j u z) α α f r t := by
    funext w
    simp only [tilt,Resolve.charge,Resolve.price,amplitude,effective,amp_power ha hj]
  intro f r s t hst hr B hb
  rw [e f r t,e f r s]
  exact ht f r s t hst hr B hb

variable [F.IsComplete P] [F.IsRightContinuous]

theorem effective_source (h : Evolution p P F (fun _ => μ) X x)
    (hu : DensityNow P F U u) (hz : DensityNow P F Z z)
    (e : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) (f : Probe) {T : ℝ≥0} (ht : (T:ℝ) < r) :
    Integrable (fun q : (ℝ × Ω) × ℝ => rateSpace (effective p.j u z) p f r q.1.1 q.1.2 q.2)
      ((joint P T).prod volume) := by
  have hi := source_integrable h f ht
  have ma := add_density_joint (lower_density h.paths) hu hz e T
  have mf := f.flow_cont.measurable.comp (show Measurable
    (fun q : (ℝ × Ω) × ℝ => (r-(q.1.1.toNNReal : ℝ),q.2)) by fun_prop)
  exact mixed_rate_integrable (α := p.a)
    (x := fun q : (ℝ × Ω) × ℝ => x q.1.1.toNNReal q.1.2 q.2) p.hj mf
    (fun q => (f.flow _).pos _) (field_ambient hu.pred) (field_ambient hz.pred) ma hi

theorem physical_mixed (h : Evolution p P F (fun _ => μ) X x)
    (hu : DensityNow P F U u) (hz : RandomPaths P F p.a (fun _ => δ) Z z)
    (e : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (ht : TiltEquation P F Z (amplitude p.a p.j u z) p.a p.a) :
    PhysicalData P F Z (effective p.j u z) p := by
  let H : Layer P F p.a (fun _ => δ) Z z (effective p.j u z) :=
    ⟨hz,effective_pred hu.pred hz.predictable p.j⟩
  have source (f : Probe) {r : ℝ} {T : ℝ≥0} (hr : (T:ℝ) < r) :=
    effective_source h hu (lower_density hz) e f hr
  have priceI (f : Probe) {r : ℝ} {T : ℝ≥0} (hr : (T:ℝ) < r) :
      PriceInt P (effective p.j u z) p.a p.j f r T :=
    (source f hr).integral_prod_left
  exact ⟨hz.adapted,H.predictable,
    fun f r => hz.cadlag.mono fun _ hw => flow_cadlag f r hw,
    effective_mass (lower_density h.paths) hu (lower_density hz) e p.hj,
    fun f _ _ hr => source f hr,fun f _ _ hr => layer_obs_integrable H (priceI f hr),
    fun f r b s => layer_obs_adapted H p.j f r b s,
    fun f _ _ _ hs hr _ hb => layer_drift_balance
      (transfer_tilt (zero_lt_one.trans_le p.ha) p.hj ht) H (priceI f hr) hs hr hb⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.effective
#print axioms SHEUnified.Group19.effective
#check @SHEUnified.Group19.amplitude
#print axioms SHEUnified.Group19.amplitude
#check @SHEUnified.Group19.effective_pred
#print axioms SHEUnified.Group19.effective_pred
#check @SHEUnified.Group19.amplitude_pred
#print axioms SHEUnified.Group19.amplitude_pred
#check @SHEUnified.Group19.field_ambient
#print axioms SHEUnified.Group19.field_ambient
#check @SHEUnified.Group19.DensityNow
#print axioms SHEUnified.Group19.DensityNow
#check @SHEUnified.Group19.lower_density
#print axioms SHEUnified.Group19.lower_density
#check @SHEUnified.Group19.zero_density
#print axioms SHEUnified.Group19.zero_density
#check @SHEUnified.Group19.add_density
#print axioms SHEUnified.Group19.add_density
#check @SHEUnified.Group19.add_density_joint
#print axioms SHEUnified.Group19.add_density_joint
#check @SHEUnified.Group19.mixed_clock
#print axioms SHEUnified.Group19.mixed_clock
#check @SHEUnified.Group19.effective_mass
#print axioms SHEUnified.Group19.effective_mass
#check @SHEUnified.Group19.transfer_tilt
#print axioms SHEUnified.Group19.transfer_tilt
#check @SHEUnified.Group19.effective_source
#print axioms SHEUnified.Group19.effective_source
#check @SHEUnified.Group19.physical_mixed
#print axioms SHEUnified.Group19.physical_mixed
