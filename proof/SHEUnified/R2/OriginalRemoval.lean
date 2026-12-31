import SHEUnified.R2.CapRemoval
import SHEUnified.R2.HorizonRestriction
import SHEUnified.R2.CoefficientVersion

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- The capped and unrestricted equations are stated on the original
driver. The state exceptional set is allowed to depend on its time.
The field exceptional set is independent of the integer cap. -/
def StableRemoval
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Heat) (T : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (Z : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) : Prop :=
  let σ := capTime D hu hb
  let Y := stateProcess σ T X
  let u := patch σ H
  Adapted F Y ∧ PredictableField F u ∧ Square P T univ u ∧
  Full D A T univ c u G ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, ∀ i, (p.1 : WithTop ℝ≥0) ≤ σ i ω →
    u p.1 ω p.2 = H i p.1 ω p.2) ∧
  (∀ w, HorizonFull D A T univ c w G →
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = w p.1 ω p.2) ∧
  ((∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2) →
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2) ∧
  (∀ s ≤ T,
    (∀ᵐ ω ∂P, ∀ i, (s : WithTop ℝ≥0) < σ i ω → Y s ω = X s i ω) ∧
    (∀ᵐ ω ∂P, ∀ᶠ i in atTop, Y s ω = X s i ω) ∧
    FullFormulas D s univ c u (Y s) (K s) (Z s) ∧
    ∀ w N, HorizonFull D A T univ c w G →
      FullFormulas D s univ c w N (K s) (Z s) → Y s =ᵐ[P] N) ∧
  ∀ (H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X' : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ),
    (∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ H' i p.1 ω p.2) →
    (∀ s ≤ T, ∀ i, ∀ᵐ ω ∂P, (X s i ω).toMeasure ≤ (X' s i ω).toMeasure) →
    ∀ s ≤ T, Ordered P T (Y s) (stateProcess σ T X' s) u (patch σ H')

theorem cap_horizon_transport
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat} (hA : RestrictsHeat A)
    {c d u : ℝ≥0 → Ω → ℝ → ℝ} {G : Ω → ℝ × ℝ → ℝ} {L M : ℝ}
    (hc : PredictableField F c) (hd : Multiplier F U d L)
    (he : SameCoefficient P T U c U d) (h : HorizonCap D A T U M c u G) :
    Capped D A T U M d u G := by
  apply (horizon_cap_iff D hu hb hA hd).mp
  obtain ⟨hp,hf,X,hx,ex⟩ := h
  refine ⟨hp,hf,X,same_jump_version D hu hu measurableSet_Ioc
    (fun _ e => e.1) hc hd.pred hp he hx,?_⟩
  filter_upwards [ex,same_drift_version a hu hu A he u M] with ω hw eq
  rw [← eq]
  exact hw

theorem full_horizon_transport
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat} (hA : RestrictsHeat A)
    {c d u : ℝ≥0 → Ω → ℝ → ℝ} {G : Ω → ℝ × ℝ → ℝ} {L : ℝ}
    (hc : PredictableField F c) (hd : Multiplier F U d L)
    (he : SameCoefficient P T univ c U d) (h : HorizonFull D A T univ c u G) :
    Full D A T U d u G := by
  apply (horizon_full_iff D hu hb hA hd).mp
  obtain ⟨hp,hf,X,hx,ex⟩ := h
  exact ⟨hp,hf,X,same_jump_version D MeasurableSet.univ hu measurableSet_Ioi
    Subset.rfl hc hd.pred hp he hx,ex⟩

theorem full_mark_transport
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) {A : Heat} {c d u : ℝ≥0 → Ω → ℝ → ℝ} {G : Ω → ℝ × ℝ → ℝ}
    (hc : PredictableField F c) (hd : PredictableField F d)
    (he : SameCoefficient P T U d univ c) (h : Full D A T U d u G) :
    Full D A T univ c u G := by
  refine ⟨h.1,h.2.1,?_⟩
  intro s hs
  obtain ⟨X,hx,ex⟩ := h.2.2 s hs
  exact ⟨X,same_jump_version D hu MeasurableSet.univ measurableSet_Ioi
    Subset.rfl hd hc h.1 (same_coefficient_prefix he hs) hx,ex⟩

theorem full_formula_transport
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {S : ℝ≥0} {U V : Set ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    {c d u : ℝ≥0 → Ω → ℝ → ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
    (hk : ∀ φ, Measurable φ → Measurable (K φ))
    (hc : PredictableField F c) (hd : PredictableField F d) (hp : PredictableField F u)
    (he : SameCoefficient P S U c V d)
    (h : FullFormulas D S U c u Y K Z) :
    FullFormulas D S V d u Y K Z := by
  intro φ hm B hB
  obtain ⟨J,hj⟩ := h φ hm B hB
  exact ⟨J,full_pair_version D hu hv hc hd hp he (hk φ hm) hj⟩

theorem stable_removal_from_caps
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat} (hA : RestrictsHeat A)
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {G : Ω → ℝ × ℝ → ℝ} {K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {Z : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (hk : ∀ s φ, Measurable φ → Measurable (K s φ))
    (h : ∀ i : ℕ, HorizonCap D A T U (i+1 : ℝ) c (H i) G)
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (K s) (Z s))
    (assemble : ∀ d, Multiplier F U d L →
      (∀ i : ℕ, Capped D A T U (i+1 : ℝ) d (H i) G) →
      (∀ s ≤ T, CapFormulas D s U d H (X s) (K s) (Z s)) →
      Removal D hu hb A T d H X G K Z) :
    StableRemoval D hu hb A T c H X G K Z := by
  obtain ⟨d,hd,he0,he⟩ := bounded_coefficient_version hu pc hL hbound
  have cap (i : ℕ) := cap_horizon_transport D hu hb hA pc hd he0 (h i)
  have caps : ∀ s ≤ T, CapFormulas D s U d H (X s) (K s) (Z s) := by
    intro s hs φ hm B hB i
    obtain ⟨J,hj⟩ := hx s hs φ hm B hB i
    exact ⟨J,cap_pair_version D hu hu pc hd.pred (h i).1
      (same_coefficient_prefix he0 hs) (hk s φ hm) hj⟩
  obtain ⟨had,hfull,hstrip,hunique,hpos,hstate,hord⟩ := assemble d hd cap caps
  have hf := full_mark_transport D hu pc hd.pred (same_coefficient_symm he) hfull
  refine ⟨had,hf.1,hf.2.1,hf,hstrip,
    fun w hw => hunique w (full_horizon_transport D hu hb hA pc hd he hw),hpos,?_,hord⟩
  intro s hs
  obtain ⟨ha,hf',hu'⟩ := hstate s hs
  have he' := same_coefficient_prefix he hs
  refine ⟨ha,?_,full_formula_transport D hu MeasurableSet.univ (hk s)
    hd.pred pc hf.1 (same_coefficient_symm he') hf',?_⟩
  · filter_upwards [ha,cover_time D hu hb s] with ω hw hc using hc.mono fun i hi => hw i hi
  intro w N hw hn
  exact hu' w N (full_horizon_transport D hu hb hA pc hd he hw)
    (full_formula_transport D MeasurableSet.univ hu (hk s) pc hd.pred hw.1 he' hn)

theorem stable_free_density_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, HorizonCap D freeHeat T U (i+1 : ℝ) c (H i)
      (startFlow ξ + sourceFlow q))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (heatTest s)
      (densityStart s (heatTest s) ξ q)) :
    StableRemoval D hu hb freeHeat T c H X
      (startFlow ξ + sourceFlow q)
      heatTest (fun s => densityStart s (heatTest s) ξ q) := by
  exact stable_removal_from_caps D hu hb free_heat_restricts pc hL hbound
    (fun s φ hm => heatTest_meas s hm) h hx
    (fun d hd hh hhx => free_density_removal D hu hb hd hξ hq hh hhx)

theorem stable_free_inserted_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, HorizonCap D freeHeat T U (i+1 : ℝ) c (H i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (heatTest s)
      (insertStart s (heatTest s) ξ I)) :
    StableRemoval D hu hb freeHeat T c H X
      (beforeInput I (startFlow ξ) impulseFlow)
      heatTest (fun s => insertStart s (heatTest s) ξ I) := by
  exact stable_removal_from_caps D hu hb free_heat_restricts pc hL hbound
    (fun s φ hm => heatTest_meas s hm) h hx
    (fun d hd hh hhx => free_inserted_removal D hu hb hd hξ hh hhx)

theorem stable_killed_density_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, HorizonCap D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) ((V.test W) s)
      (densityStart s ((V.test W) s) ξ q)) :
    StableRemoval D hu hb (V.pathDensity W bm).heat T c H X
      (V.initial W ξ + V.source W q)
      (V.test W) (fun s => densityStart s ((V.test W) s) ξ q) := by
  exact stable_removal_from_caps D hu hb (window_heat_restricts V W bm) pc hL hbound
    (fun s φ hm => V.test_meas W s hm) h hx
    (fun d hd hh hhx => killed_density_removal D hu hb hd V W bm hξ hq hh hhx)

theorem stable_killed_inserted_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, HorizonCap D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) ((V.test W) s)
      (insertStart s ((V.test W) s) ξ I)) :
    StableRemoval D hu hb (V.pathDensity W bm).heat T c H X
      (beforeInput I (V.initial W ξ) (V.impulse W))
      (V.test W) (fun s => insertStart s ((V.test W) s) ξ I) := by
  exact stable_removal_from_caps D hu hb (window_heat_restricts V W bm) pc hL hbound
    (fun s φ hm => V.test_meas W s hm) h hx
    (fun d hd hh hhx => killed_inserted_removal D hu hb hd V W bm hξ hh hhx)

end SHEUnified.R2

