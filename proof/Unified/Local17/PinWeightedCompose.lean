/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Compose.lean. -/
import Unified.Local17.PinWeightedLocality
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild G17Closed.Joint G17Closed.Conditional
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : FiniteMeasure ℝ} {U : Ω → Slice} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {a γ p q : ℝ} {B K : ℝ≥0∞}
    {T : ℝ≥0} {J : Test → Ω → ℝ}

def Strips (P : Measure Ω) (u : Paths.Field Ω) (μ : FiniteMeasure ℝ)
    (a γ p : ℝ) (K : ℝ≥0∞) :=
  ∀ r : ℝ, 0 < r → ∀ y, StripInputs P (fun ω => scaled r (scaling a γ) (field u ω))
    (Weighted.start μ r (scaling a γ)) a (a*γ) p y K

def coefficient (a γ p q : ℝ) (B K : ℝ≥0∞) :=
  (rootC a p q B (boundC a (a*γ) p K)).toReal

theorem smoothed_of_strips (path : Paths.PathData P F a μ X u)
    (op : Operator P X T J) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hp : 1 ≤ p) (hq : 0 < q) (hqa : q ≤ a*p) (hk : K ≠ ⊤) (hb : B ≠ ⊤)
    (hi : LMass P (field u) (a*γ)) (strips : Strips P u μ a γ p K)
    (windows : HeatWindows P F (field u) J a γ q T B) :
    SmoothedBound P μ J T (scaling a γ) γ q (coefficient a γ p q B K) := by
  apply smoothed_of_windows path op ha ha' hg hg' hp hq hqa hk hb hi _ windows
  intro r hr x
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  exact local_of_strips (by positivity)
    (scaled_measurable _ _ (field_measurable F path.predictable)) (strips r hr x)

theorem centered_of_strips (path : Paths.PathData P F a μ X u)
    (op : Operator P X T J) (ht : 0 < T) (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1)
    (range : (1 ≤ q ∧ q < a ∧ p = 1) ∨ (a = 2 ∧ 2 ≤ q ∧ p = q/2))
    (hk : K ≠ ⊤) (hb : B ≠ ⊤)
    (hi : LMass P (field u) (a*γ)) (strips : Strips P u μ a γ p K)
    (windows : HeatWindows P F (field u) J a γ q T B) :
    ∃ v : Ω → ℝ → ℝ≥0, (∀ x, Measurable fun ω => v ω x) ∧
      (∀ᵐ ω ∂P, Continuous (v ω) ∧ (X T ω : Measure ℝ) = Paths.densityMeasure (v ω)) ∧
      ∀ x, eLpNorm (fun ω => (v ω x : ℝ) - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (coefficient a γ p q B K *
          ((T:ℝ)^scaling a γ + (T:ℝ)^(scaling a γ*(1-γ))*HeatStart.evolve μ T x^γ)) := by
  have hh : 1 ≤ p ∧ 0 < q ∧ q ≤ a*p := by
    rcases range with ⟨h,h',rfl⟩|⟨rfl,h,rfl⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  obtain ⟨v,hv,hd⟩ := path.fixed T ht
  exact ⟨v,hv,hd,centered_density op ht path.cadlag path.initial path.adapted.measurable v hv hd
    ((div_nonneg zero_le_one (zero_le_one.trans ha.le)).trans hg)
    (smoothed_of_strips path op ha ha' hg hg' hh.1 hh.2.1 hh.2.2 hk hb hi strips windows)⟩

theorem predictable_of_strips (path : Paths.PathData P F a μ X u)
    {t : ℝ} (ht : 0 < t) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : (a < 2 ∧ q = a*γ ∧ p = 1) ∨ (a = 2 ∧ 2 ≤ q ∧ p = q/2))
    (hk : K ≠ ⊤) (hb : B ≠ ⊤)
    (op : ∀ s ∈ Ioc 0 t, Operator P X s.toNNReal J)
    (hi : LMass P (field u) (a*γ)) (strips : Strips P u μ a γ p K)
    (windows : ∀ s ∈ Ioc 0 t, HeatWindows P F (field u) J a γ q s.toNNReal B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (a < 2 → (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞) ^ (a * γ) ∂P) ≤
        ENNReal.ofReal (L * (1 + z.1 ^ (-(a * γ) / 2)))) ∧
      (a = 2 → (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞) ^ q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (L * (1 + z.1 ^ (-(1/2 : ℝ))))) := by
  have ha0 := zero_lt_one.trans ha
  have hj := (div_le_iff₀' ha0).mp hg
  have hj' := mul_lt_mul_of_pos_left hg' ha0
  have hh : 1 ≤ p ∧ 0 < q ∧ q ≤ a*p := by
    rcases hq with ⟨h,rfl,rfl⟩|⟨rfl,h,rfl⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  exact predictable_of_smoothed path ht ha ha' hg hg' (show 0 ≤ coefficient a γ p q B K from
    ENNReal.toReal_nonneg) (hq.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)) op
    (fun s hs => smoothed_of_strips path (op s hs) ha ha' hg hg' hh.1 hh.2.1 hh.2.2 hk hb hi
      strips (windows s hs))
end G17Closed.Weighted
