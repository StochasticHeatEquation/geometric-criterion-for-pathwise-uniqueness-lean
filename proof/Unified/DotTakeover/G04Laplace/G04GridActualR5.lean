import Unified.DotTakeover.G04Laplace.G04GridCellR4
import Unified.DotTakeover.G04Laplace.G04GridTelescopeR3
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth Weights

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set Ω} {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {V : Paths.Process E} {v : Paths.Field E}
    {η : E → WithTop ℝ≥0} {J : E → List Hit} {α γ ε L C : ℝ}
    {T s t p q : ℝ≥0} {W : Iterate.Family} {μ : Iterate.Space} {b : Branch} {f₀ : ℝ → ℝ}

def aliveEvent (σ : E → WithTop ℝ≥0) (s : ℝ≥0) : Set E := {ζ | (s:WithTop ℝ≥0) < σ ζ}

theorem aliveEvent_meas {σ : E → WithTop ℝ≥0} (hs : IsStoppingTime G σ) (s : ℝ≥0) :
    MeasurableSet[G s] (aliveEvent σ s) := by
  have he : aliveEvent σ s = {ζ | σ ζ ≤ (s:WithTop ℝ≥0)}ᶜ := by
    ext ζ
    change (s:WithTop ℝ≥0) < σ ζ ↔ ¬σ ζ ≤ (s:WithTop ℝ≥0)
    exact (not_le : ¬ σ ζ ≤ (s:WithTop ℝ≥0) ↔ (s:WithTop ℝ≥0) < σ ζ).symm
  rw [he]
  exact (hs s).compl

theorem aliveEvent_antitone (σ : E → WithTop ℝ≥0) : Antitone (aliveEvent σ) := by
  intro s t h ζ hz
  exact (WithTop.coe_le_coe.mpr h).trans_lt hz

def stateExpectation (P : Measure Ω) (Q : Measure E) (B : Set Ω) (A : Set E)
    (h : ℝ) (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ in A, ∫⁻ ω in B, laplacePair h (X₀ ω) (V₀ ζ) ∂P ∂Q

def crossingPayment (P : Measure Ω) (Q : Measure E) (B : Set Ω) (h : ℝ)
    (X₀ : Ω → FiniteMeasure ℝ) (V : Paths.Process E) (σ : E → WithTop ℝ≥0)
    (T s t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ζ in aliveEvent σ s \ aliveEvent σ t,
    ∫⁻ ω in B, laplacePair (h+(t:ℝ)-((min t (endTime T σ ζ):ℝ≥0):ℝ))
      (X₀ ω) (Lock.hold V σ T t ζ) ∂P ∂Q

theorem crossingPayment_le (h : ℝ) (X₀ : Ω → FiniteMeasure ℝ) (V : Paths.Process E)
    (σ : E → WithTop ℝ≥0) (T s t : ℝ≥0) :
    crossingPayment P Q B h X₀ V σ T s t ≤ Q (aliveEvent σ s \ aliveEvent σ t) := by
  unfold crossingPayment
  calc
    _ ≤ ∫⁻ _ζ in aliveEvent σ s \ aliveEvent σ t, (1:ℝ≥0∞) ∂Q := by
      apply lintegral_mono
      intro ζ
      calc
        _ ≤ ∫⁻ _ω in B, (1:ℝ≥0∞) ∂P := lintegral_mono fun ω => laplacePair_le_one _ _ _
        _ ≤ 1 := by
          rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
          exact (measure_mono (subset_univ B)).trans_eq measure_univ
    _ = _ := by simp

/-- Exact two-time cell on independent product of the original forward
and stopped-dual spaces. The only interface is the actual forward-cell
equality, separately proved for both forward drivers. -/
theorem actual_grid_cell_core (σ : E → WithTop ℝ≥0)
    (hV : Adapted G V) (hcad : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ)) (hsigma : IsStoppingTime G σ)
    (hX : Adapted F X) (hst : s ≤ t) (htT : t ≤ T) (hpq : p ≤ q)
    (hDelta : (q:ℝ)-p = (t:ℝ)-s) (h : ℝ) (hh : 0 < h)
    (payForward payDual : FiniteMeasure ℝ → ℝ≥0∞)
    (hF : ∀ ν, (∫⁻ ω in B, laplacePair h (X q ω) ν ∂P) =
      (∫⁻ ω in B, laplacePair (h+(q:ℝ)-p) (X p ω) ν ∂P) + payForward ν)
    (hD : ∀ ν, (∫⁻ ζ in aliveEvent σ s,
      laplacePair (h+(t:ℝ)-((min t (endTime T σ ζ):ℝ≥0):ℝ)) ν (Lock.hold V σ T t ζ) ∂Q) =
        (∫⁻ ζ in aliveEvent σ s,laplacePair (h+(t:ℝ)-s) ν (V s ζ) ∂Q) + payDual ν) :
    stateExpectation P Q B (aliveEvent σ s) h (X q) (V s) +
      (∫⁻ ω in B, payDual (X p ω) ∂P) =
      stateExpectation P Q B (aliveEvent σ t) h (X p) (V t) +
      crossingPayment P Q B h (X p) V σ T s t +
      (∫⁻ ζ in aliveEvent σ s, payForward (V s ζ) ∂Q) := by
  let A := aliveEvent σ s
  let A' := aliveEvent σ t
  let L₀ (z : Ω × E) := laplacePair h (X q z.1) (V s z.2)
  let M₀ (z : Ω × E) := laplacePair (h+(t:ℝ)-s) (X p z.1) (V s z.2)
  let N₀ (z : Ω × E) := laplacePair (h+(t:ℝ)-((min t (endTime T σ z.2):ℝ≥0):ℝ))
    (X p z.1) (Lock.hold V σ T t z.2)
  have hA : MeasurableSet[G s] A := aliveEvent_meas hsigma s
  have hA' : MeasurableSet A' := G.le t _ (aliveEvent_meas hsigma t)
  have hAincl : A' ⊆ A := aliveEvent_antitone σ hst
  have hmXp : Measurable (X p) := (hX p).mono (F.le p) le_rfl
  have hmXq : Measurable (X q) := (hX q).mono (F.le q) le_rfl
  have hmV : Measurable (V s) := (hV s).mono (G.le s) le_rfl
  have hmV' : Measurable (Lock.hold V σ T t) :=
    ((Lock.adapted hsigma hV hcad T) t).mono (G.le t) le_rfl
  have hmTime : Measurable (fun ζ => min t (endTime T σ ζ)) :=
    (Lock.time_meas hsigma t T).mono (G.le t) le_rfl
  have hLmap : Measurable (fun z : Ω × E => (h,X q z.1,V s z.2)) :=
    measurable_const.prodMk ((hmXq.comp measurable_fst).prodMk (hmV.comp measurable_snd))
  have hMmap : Measurable (fun z : Ω × E => (h+(t:ℝ)-s,X p z.1,V s z.2)) :=
    measurable_const.prodMk ((hmXp.comp measurable_fst).prodMk (hmV.comp measurable_snd))
  have hNmap : Measurable (fun z : Ω × E => (h+(t:ℝ)-((min t (endTime T σ z.2):ℝ≥0):ℝ),
      X p z.1,Lock.hold V σ T t z.2)) :=
    (measurable_const.sub (measurable_coe_nnreal_real.comp
      (hmTime.comp measurable_snd))).prodMk ((hmXp.comp measurable_fst).prodMk (hmV'.comp measurable_snd))
  have hL₀ : Measurable L₀ := by
    change Measurable (fun z : Ω × E => (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) =>
      laplacePair w.1 w.2.1 w.2.2) (h,X q z.1,V s z.2))
    exact @Measurable.comp _ _ _ _ _ _
      (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2)
      (fun z : Ω × E => (h,X q z.1,V s z.2)) laplacePair_meas hLmap
  have hM₀ : Measurable M₀ := by
    change Measurable (fun z : Ω × E => (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) =>
      laplacePair w.1 w.2.1 w.2.2) (h+(t:ℝ)-s,X p z.1,V s z.2))
    exact @Measurable.comp _ _ _ _ _ _
      (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2)
      (fun z : Ω × E => (h+(t:ℝ)-s,X p z.1,V s z.2)) laplacePair_meas hMmap
  have hN₀ : Measurable N₀ := by
    change Measurable (fun z : Ω × E => (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) =>
      laplacePair w.1 w.2.1 w.2.2) (h+(t:ℝ)-((min t (endTime T σ z.2):ℝ≥0):ℝ),
      X p z.1,Lock.hold V σ T t z.2))
    exact @Measurable.comp _ _ _ _ _ _
      (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2)
      (fun z : Ω × E => (h+(t:ℝ)-((min t (endTime T σ z.2):ℝ≥0):ℝ),
        X p z.1,Lock.hold V σ T t z.2)) laplacePair_meas hNmap
  have hF₀ (ζ : E) : (∫⁻ ω in B, L₀ (ω,ζ) ∂P) =
      (∫⁻ ω in B, M₀ (ω,ζ) ∂P) + payForward (V s ζ) := by
    have hlag : h+(q:ℝ)-p = h+(t:ℝ)-s := by linarith
    simpa only [L₀,M₀,hlag] using hF (V s ζ)
  have hD₀ (ω : Ω) : (∫⁻ ζ in A, N₀ (ω,ζ) ∂Q) =
      (∫⁻ ζ in A, M₀ (ω,ζ) ∂Q) +
      payDual (X p ω) := hD (X p ω)
  have hbal := cell_product_balance L₀ M₀ N₀ hL₀ hM₀ hN₀ (fun ζ => payForward (V s ζ))
    (fun ω => payDual (X p ω)) hF₀ hD₀
  have hsplit : (∫⁻ ζ in A, ∫⁻ ω in B, N₀ (ω,ζ) ∂P ∂Q) =
      stateExpectation P Q B A' h (X p) (V t) + crossingPayment P Q B h (X p) V σ T s t := by
    rw [setLIntegral_split A A' hA' hAincl]
    apply congrArg₂ (fun a b : ℝ≥0∞ => a+b) _ rfl
    unfold stateExpectation
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA'] with ζ hz
    have htE : t ≤ endTime T σ ζ := by
      rw [← WithTop.coe_le_coe,coe_end,le_min_iff,WithTop.coe_le_coe]
      exact ⟨htT,(show (t:WithTop ℝ≥0) < σ ζ from hz).le⟩
    apply lintegral_congr
    intro ω
    unfold N₀
    rw [min_eq_left htE,Lock.live htE,show h+(t:ℝ)-t=h by ring]
  rw [hsplit] at hbal
  exact hbal

theorem actual_grid_cell (D : Driving Q G b)
    (hw : GlobalLaw α (b.drift ε) W)
    (he : EvolutionOn Q G μ W α ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J α γ b ε L C T)
    (hX : Adapted F X) (hst : s ≤ t) (htT : t ≤ T) (hpq : p ≤ q)
    (hDelta : (q:ℝ)-p = (t:ℝ)-s) (h : ℝ) (hh : 0 < h)
    (payForward : FiniteMeasure ℝ → ℝ≥0∞)
    (hF : ∀ ν, (∫⁻ ω in B, laplacePair h (X q ω) ν ∂P) =
      (∫⁻ ω in B, laplacePair (h+(q:ℝ)-p) (X p ω) ν ∂P) + payForward ν) :
    let σ := first η T α v C
    stateExpectation P Q B (aliveEvent σ s) h (X q) (V s) +
      (∫⁻ ω in B, dualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h hh (X p ω) ∂P) =
      stateExpectation P Q B (aliveEvent σ t) h (X p) (V t) +
      crossingPayment P Q B h (X p) V σ T s t +
      (∫⁻ ζ in aliveEvent σ s, payForward (V s ζ) ∂Q) := by
  intro σ
  have hr := ho.raw.stopped
  have hA := aliveEvent_meas hr.stopping s
  exact actual_grid_cell_core σ hr.adapted hr.paths hr.stopping hX hst htT hpq hDelta h hh
    payForward (dualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h hh) hF
    (dual_smoothed_cell D hw he ho hst htT hA (fun ζ hz => hz) h hh)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.crossingPayment_le
#print axioms G04.Dual.Grid.actual_grid_cell
