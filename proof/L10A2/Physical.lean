import L10A2.Entry
import L07DampFinal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

def physical (O : Option (ℝ × ℝ)) : Dom := O.map openInterval

theorem physical_domain (O : Option (ℝ × ℝ)) :
    (area (physical O)).V = spatialDomain O := by cases O <;> rfl

theorem physical_kernel (O : Option (ℝ × ℝ)) (d y x : ℝ) :
    row (physical O) (d,y) x = stableKernel O d y x := by cases O <;> rfl

theorem physical_test (O : Option (ℝ × ℝ)) (S : ℝ≥0) (φ : ℝ → ℝ) :
    endpoint (physical O) S φ = stableTest O S φ := by cases O <;> rfl

/-- The one-emission identity on the original finite measure. -/
theorem physical_mass (O : Option (ℝ × ℝ)) (T : ℝ≥0) (hr : 0 ≤ r) :
    OneMass (physical O) r T := by
  intro t _ s hs η f hf
  obtain ⟨hm,B,hb⟩ := hf
  have h := Damping07.test_clock O η hs.le hr hm hb
  have hmap : (box t univ).map liftPoint = Clock.spaceTime t := real_time_strip t
  have mi := Damping07.test_int O η s t hr hm hb
  rw [← hmap] at mi
  rw [← hmap,integral_map lift_meas.aemeasurable mi.aestronglyMeasurable] at h
  simp only [Damping07.read,ite_eq_right hs.ne,Damping07.damp,mul_assoc,
    integral_const_mul,Damping07.column_read O η hs hm hb] at h
  rw [physical_test]
  unfold massRead
  refine h.symm.trans ?_
  refine congrArg₂ (· + ·) rfl ?_
  apply congrArg (r * ·)
  apply integral_congr_ae
  filter_upwards with z
  simp only [liftPoint,Prod.map,id_eq,Damping07.field,Damping07.damp,Damping07.column,
    NNReal.coe_lt_coe,Real.toNNReal_coe,physical_kernel]

theorem physical_single (O : Option (ℝ × ℝ)) (T : ℝ≥0) (hr : 0 ≤ r) :
    Single (physical O) r T :=
  single_of_oneMass (physical_mass O T hr)

theorem physical_rate (hδ : 0 < δ) (hL : 0 ≤ L) (hr : tail a δ * L ≤ r) : 0 ≤ r :=
  (mul_nonneg (tail_nn a hδ) hL).trans hr

theorem physical_order [IsFiniteMeasure M] [IsFiniteMeasure N]
    (hδ : 0 < δ) (hr : tail a δ * L ≤ r)
    (hMN : M ≤ N) (hOP : spatialDomain O ⊆ spatialDomain P)
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {U : Set ℝ}
    {c x y : ℝ≥0 → Ω → ℝ → ℝ}
    (hU : MeasurableSet U) (hB : Bornology.IsBounded U) (hc : Multiplier F U c L)
    (hn : ∀ s ω z, 0 ≤ c s ω z) (hx : PredictableField F x) (hy : PredictableField F y)
    (ω : Ω) (hu : MemLp (slice x ω) 2 (Clock.spaceTime T))
    (hv : MemLp (slice y ω) 2 (Clock.spaceTime T))
    (h : Original (physical O) M T a δ (slice c ω) (slice x ω))
    (h' : Original (physical P) N T a δ (slice c ω) (slice y ω)) :
    (∀ᵐ p ∂box T univ, 0 ≤ x p.1 ω p.2 ∧ x p.1 ω p.2 ≤ y p.1 ω p.2) ∧
    ∀ S ≤ T, ∀ R ∈ ringSets, 0 ≤ frozenRead (physical O) M a S U δ c x (oneSet R) ω ∧
      frozenRead (physical O) M a S U δ c x (oneSet R) ω ≤
        frozenRead (physical P) N a S U δ c y (oneSet R) ω := by
  have hr' := physical_rate hδ hc.nonneg hr
  have hs : nested (physical O) (physical P) := by
    rw [nested,physical_domain,physical_domain]
    exact hOP
  exact from_one_mass hδ (physical_mass O T hr') (physical_mass P T hr') hr
    hU hB hc hn hx hy hs hMN ω hu hv h h'

end Unified.Theory11.BandClosure.A2
end
