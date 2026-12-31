import Unified.Theory10.WindowSupport

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {N : ℕ → Ω → FiniteMeasure ℝ}
namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

/-- The free terminal measures N are inputs. The killed terminal measures
are produced, jointly with the formulas that enter cap removal. -/
def Recovered (A : Heat) (T S : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (N : ℕ → Ω → FiniteMeasure ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∃ X : ℕ → Ω → FiniteMeasure ℝ,
    CapFormulas D S U c H X (V.test W S) Z ∧
    V.Supported P X N (capTime D hu hb) S ∧
    Realized D hu hb A T S c H X G (V.test W S) Z

include hc in
theorem recover (hS : S ≤ T) (hx : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (H i) G)
    (hz : KnownRead P F S Z) (hout : Z (oneSet V.Vᶜ) = 0)
    (ho : ∀ i : ℕ, RingOrder D S U (i+1 : ℝ) c (H i) (V.test W S) Z (N i)) :
    V.Recovered D hu hb W A T S c H N G Z := by
  have hk := V.regular W S
  obtain ⟨X,_,he,hf⟩ := identify_caps D hu hb A hc hS hx hk hz ho
  refine ⟨X,hf,V.supported D W hout hf he _,realize D hu hb A hc hx ?_ hf⟩
  intro φ hφ B hB
  exact readings D hu hb A hc hS hx (hk.meas hφ) (hk.bound hB) (hz.1 φ ⟨hφ,B,hB⟩)

include hc in
theorem recover_density (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (ho : ∀ i : ℕ, RingOrder D S U (i+1 : ℝ) c (H i) (V.test W S)
      (densityStart S (V.test W S) ξ q) (N i)) :
    V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
      (V.initial W ξ + V.source W q) (densityStart S (V.test W S) ξ q) := by
  refine V.recover D hu hb _ hc W hS hx (known_density (V.regular W S) hS hξ hq) ?_ ho
  funext ω
  simp [densityStart,V.outside_test W,startRead,massRead,sourceRead]

include hc in
theorem recover_inserted (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (ho : ∀ i : ℕ, RingOrder D S U (i+1 : ℝ) c (H i) (V.test W S)
      (insertStart S (V.test W S) ξ I) (N i)) :
    V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
      (beforeInput I (V.initial W ξ) (V.impulse W)) (insertStart S (V.test W S) ξ I) := by
  refine V.recover D hu hb _ hc W hS hx (known_insert (V.regular W S) I S hξ) ?_ ho
  funext ω
  simp [insertStart,V.outside_test W,startRead,massRead,impulseRead,impulseTest]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_self (0 : ℝ)

end Window
end Unified.Theory10
