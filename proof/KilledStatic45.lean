import KilledPath45
import Unified.Theory10.WindowSupport
import Unified.Theory10.Realized
import Unified.MildStableRisk
import Unified.TailStableProj
import Unified.BridgeRestart

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open Unified.Stable (Index MarkedPRM Compensated futureSet)
open Unified.Gaussian (pair)
set_option maxHeartbeats 800000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {T t s : ℝ≥0} {U : Set ℝ} {V : Window}
    {ξ : Ω → FiniteMeasure ℝ} {c u : ℝ≥0 → Ω → ℝ → ℝ}
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {φ : ℝ → ℝ} {B : ℝ}

def jumpRead45 (V : Window) (t : ℝ≥0) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (φ : ℝ → ℝ) :=
  markPart t U (Ioi 0) (scalarRead (backward c (V.test Wiener t φ)) u)

/-- The initial measure is random. Observations are made on one fixed field.
No stochastic moment or new mark cut is part of this definition. -/
structure Slab45 (D : MarkedPRM a P F) (V : Window) (T : ℝ≥0) (U : Set ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop where
  known : Measurable[F 0] ξ
  adapted : Adapted F X
  formula : ∀ t ≤ T, ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
    ∃ J, Compensated D (V.jumpRead45 t U c u φ) J ∧
      ∀ᵐ ω ∂P, evaluate (X t) φ ω = startRead ξ (V.test Wiener t φ) ω + J t ω

variable [F.IsComplete P] [F.IsRightContinuous]

theorem Slab45.support (g : Slab45 D V T U c u ξ X) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(X t ω).toMeasure, x ∈ V.V := by
  let A := V.Vᶜ
  have hA := V.opened.measurableSet.compl
  obtain ⟨J,hj,e⟩ := g.formula t ht (oneSet A)
    (measurable_const.indicator hA) 1 (by
      intro x
      simp only [oneSet,indicator,Pi.one_apply]
      split <;> simp)
  have he : V.test Wiener t (oneSet A) = 0 := V.outside_test Wiener t
  have hz : V.jumpRead45 t U c u (oneSet A) = 0 := by
    funext z
    simp [jumpRead45,he,markPart,indicator,scalarRead,backward]
  rw [hz] at hj
  filter_upwards [e,hj.unique (Compensated.zero D)] with ω hw h0
  rw [h0 t,he] at hw
  simp only [evaluate,pair,oneSet,A,integral_indicator_one hA,Measure.real,
    startRead,massRead,Pi.zero_apply,integral_zero,add_zero] at hw
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hw |>.resolve_right (measure_ne_top _ _))

theorem zero_prefix45 (D : MarkedPRM a P F) (V : Window) (U : Set ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ V.V) (φ : ℝ → ℝ) :
    ∃ J, Compensated D (V.jumpRead45 0 U c u φ) J ∧
      ∀ᵐ ω ∂P, evaluate ξ φ ω = startRead ξ (V.test Wiener 0 φ) ω + J 0 ω := by
  have he : V.jumpRead45 0 U c u φ = 0 := by
    funext z
    simp [jumpRead45,markPart]
  rw [he]
  refine ⟨0,Compensated.zero D,?_⟩
  filter_upwards [hx] with ω hw
  simp only [Pi.zero_apply,add_zero]
  apply integral_congr_ae
  filter_upwards [hw] with x h
  simp [test,indicator_of_mem h]

/-- Positive deterministic endpoints only. The same H appears at every
endpoint and the cap states are allowed to depend on the endpoint. -/
def Realized45 (D : MarkedPRM a P F) (V : Window) (T : ℝ≥0)
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0)
    (N : ℕ → Ω → FiniteMeasure ℝ) : Prop :=
  Realized D hu hb (V.pathDensity Wiener Wiener_brownian).heat T t c H N
    (V.initial Wiener ξ + V.source Wiener 0) (V.test Wiener t)
    (densityStart t (V.test Wiener t) ξ 0)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem realized_prefix45 {hu : MeasurableSet U} {hb : Bornology.IsBounded U}
    {N : ℕ → Ω → FiniteMeasure ℝ} (h : Realized45 D V T hu hb c ξ H t N)
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∃ J, Compensated D (V.jumpRead45 t U c (patch (capTime D hu hb) H) φ) J ∧
      ∀ᵐ ω ∂P, evaluate (stateAt (capTime D hu hb) t N) φ ω =
        startRead ξ (V.test Wiener t φ) ω + J t ω := by
  have hf := h.2.2.1.2.2.2.2.2.1
  obtain ⟨J,hj,e⟩ := hf φ hφ B hB
  exact ⟨J,hj,by simpa [densityStart,sourceRead] using e⟩

/-- This selection makes no intersection over uncountably many times.
It retains the actual cap witness for transfer of endpoint order. -/
theorem select_slab45 {hu : MeasurableSet U} {hb : Bornology.IsBounded U}
    (hξ : Measurable[F 0] ξ)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ V.V)
    (h : ∀ t : ℝ≥0, 0 < t → t ≤ T → ∃ N, Realized45 D V T hu hb c ξ H t N) :
    ∃ X, Slab45 D V T U c (patch (capTime D hu hb) H) ξ X ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        ∃ N, Realized45 D V T hu hb c ξ H t N ∧ X t = stateAt (capTime D hu hb) t N := by
  classical
  let X := fun t : ℝ≥0 =>
    if ht : 0 < t ∧ t ≤ T then stateAt (capTime D hu hb) t (h t ht.1 ht.2).choose else ξ
  have hx' (t : ℝ≥0) (ht : 0 < t ∧ t ≤ T) :
      X t = stateAt (capTime D hu hb) t (h t ht.1 ht.2).choose := dite_eq_left ht
  have h0 : X 0 = ξ := by simp [X]
  refine ⟨X,⟨hξ,?_,?_⟩,fun t ht hT =>
    ⟨_,(h t ht hT).choose_spec,hx' t ⟨ht,hT⟩⟩⟩
  · intro t
    by_cases ht : 0 < t ∧ t ≤ T
    · rw [hx' t ht]
      exact (h t ht.1 ht.2).choose_spec.2.2.1.2.1
    rw [show X t = ξ from dite_eq_right ht]
    exact hξ.mono (F.mono bot_le) le_rfl
  intro t ht φ hφ B hB
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e|hp
  · subst t
    rw [h0]
    exact zero_prefix45 D V U c (patch (capTime D hu hb) H) hx φ
  rw [hx' t ⟨hp,ht⟩]
  exact realized_prefix45 (h t hp ht).choose_spec hφ hB

omit m in
theorem prefix_marks45 (V : Window) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (hst : s ≤ t) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    V.jumpRead45 t U c u φ - (futureSet s univ).indicator (V.jumpRead45 t U c u φ) =
      V.jumpRead45 s U c u (fun x => V.test Wiener t φ (s,x)) := by
  funext z
  rw [Pi.sub_apply]
  by_cases hl : z.2.1 ≤ s
  · have hen : z ∉ futureSet s univ := fun e => (not_lt.mpr hl) e.1
    rw [indicator_of_notMem hen,sub_zero]
    have he : z.2 ∈ Ioc 0 t ×ˢ U ×ˢ Ioi (0:ℝ) ↔ z.2 ∈ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) :=
      ⟨fun e => ⟨⟨e.1.1,hl⟩,e.2⟩,fun e => ⟨⟨e.1.1,hl.trans hst⟩,e.2⟩⟩
    unfold jumpRead45 markPart
    by_cases hp : z.2 ∈ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ)
    · rw [indicator_of_mem (he.mpr hp),indicator_of_mem hp]
      simp only [scalarRead,backward,V.killed_comp_test45 hl hst _ hφ hB]
    rw [indicator_of_notMem (mt he.mp hp),indicator_of_notMem hp]
  have he : z ∈ futureSet s univ := ⟨lt_of_not_ge hl,trivial⟩
  have hn : z.2 ∉ Ioc 0 s ×ˢ U ×ˢ Ioi (0:ℝ) := fun e => hl e.1.2
  rw [indicator_of_mem he,sub_self]
  rw [jumpRead45,markPart,indicator_of_notMem hn]

/-- All earlier observations use one and the same physical compensated
integral (the integral may depend on the deterministic terminal test). -/
theorem Slab45.backward (g : Slab45 D V T U c u ξ X)
    (ht : t ≤ T) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∃ J, Compensated D (V.jumpRead45 t U c u φ) J ∧
      (∀ᵐ ω ∂P, evaluate (X t) φ ω = startRead ξ (V.test Wiener t φ) ω + J t ω) ∧
      ∀ s ≤ t, ∀ᵐ ω ∂P, massRead (V.test Wiener t φ) s (X s ω) =
        startRead ξ (V.test Wiener t φ) ω + J s ω := by
  obtain ⟨J,hj,ej⟩ := g.formula t ht φ hφ B hB
  refine ⟨J,hj,ej,?_⟩
  intro s hs
  let ψ := fun x => V.test Wiener t φ (s,x)
  have hm : Measurable ψ := (V.test_meas Wiener t hφ).comp measurable_prodMk_left
  obtain ⟨I,hi,ei⟩ := g.formula s (hs.trans ht) ψ hm B (fun x => V.test_bound Wiener t hB (s,x))
  have hcut := hj.sub (hj.after s)
  rw [prefix_marks45 V U c u hs hφ hB] at hcut
  have hstart : startRead ξ (V.test Wiener s ψ) = startRead ξ (V.test Wiener t φ) := by
    funext ω
    exact integral_congr_ae (ae_of_all _ fun x => V.killed_comp_test45 bot_le hs x hφ hB)
  filter_upwards [hi.unique hcut,ei] with ω hu he
  rw [hstart,hu s] at he
  simpa only [evaluate,pair,ψ,massRead,Pi.sub_apply,min_self,sub_self,sub_zero] using he

def StaticJump45 (D : MarkedPRM a P F) (V : Window) (T : ℝ≥0) (U : Set ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ,
    (∀ x, ‖φ x‖ ≤ B) → ∃ I,
      Compensated D ((futureSet s univ).indicator (V.jumpRead45 t U c u φ)) I ∧
      (∀ r ≤ s, ∀ ω, I r ω = 0) ∧
      ∀ᵐ ω ∂P, evaluate (X t) φ ω = massRead (V.test Wiener t φ) s (X s ω) + I t ω

theorem Slab45.restart (g : Slab45 D V T U c u ξ X) :
    StaticJump45 D V T U c u X := by
  intro s t hs ht φ hφ B hB
  obtain ⟨J,hj,ej,hread⟩ := g.backward ht hφ hB
  refine ⟨_,hj.after s,fun r hr ω => by simp [min_eq_right hr],?_⟩
  filter_upwards [ej,hread s hs] with ω e1 e2
  rw [e1,e2,min_eq_left hs]
  ring

theorem killed_static_jump_restart {hu : MeasurableSet U} {hb : Bornology.IsBounded U}
    (hξ : Measurable[F 0] ξ)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ V.V)
    (h : ∀ t : ℝ≥0, 0 < t → t ≤ T → ∃ N, Realized45 D V T hu hb c ξ H t N) :
    let u := patch (capTime D hu hb) H
    ∃ X, Slab45 D V T U c u ξ X ∧ StaticJump45 D V T U c u X ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(X t ω).toMeasure, x ∈ V.V) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        ∃ N, Realized45 D V T hu hb c ξ H t N ∧ X t = stateAt (capTime D hu hb) t N := by
  obtain ⟨X,g,e⟩ := select_slab45 hξ hx h
  exact ⟨X,g,g.restart,fun _ ht => g.support ht,e⟩

theorem stationary_jump_pairing (g : Slab45 D V T U c u ξ X) (ht : t ≤ T) :
    ∃ J, Compensated D (V.jumpRead45 t U c u (fun _ => 1)) J ∧
      (∀ s ≤ t, ∀ᵐ ω ∂P, massRead (V.test Wiener t (fun _ => 1)) s (X s ω) =
        startRead ξ (V.test Wiener t (fun _ => 1)) ω + J s ω) ∧
      ∀ z : Ω × Stable.Point, z.2.2.1 ∉ V.V →
        V.jumpRead45 t U c u (fun _ => 1) z = 0 := by
  obtain ⟨J,hj,_,he⟩ := g.backward ht (φ := fun _ => 1) measurable_const
    (B := 1) (by intro x; simp)
  refine ⟨J,hj,he,?_⟩
  intro z hz
  simp [jumpRead45,markPart,indicator,scalarRead,backward,
    V.killed_outside45 t (fun _ => 1) (p := (z.2.1,z.2.2.1)) hz]

end Unified.Theory10.Window
