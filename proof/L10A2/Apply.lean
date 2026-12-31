import L10A2.Table

/-! Conversion of the deterministic potential back to Theory10.tailRead and the actual terminal tests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

open Unified.Stable Unified.Couple.Lip Unified.Tail SHEUnified.R2
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    {S : ℝ≥0} {U : Set ℝ} {δ L : ℝ} {a : Index}
    {c x y : ℝ≥0 → Ω → ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {I : Inserts F n}

theorem restrict_box (S : ℝ≥0) (hU : MeasurableSet U) :
    (box S univ).restrict ((univ : Set ℝ≥0) ×ˢ U) = box S U := by
  unfold box
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hU)]
  congr 1
  ext p
  simp [and_comm]

theorem potential_read (D : Dom) (S : ℝ≥0) (a : Index) (δ : ℝ)
    (hU : MeasurableSet U) (hc : Multiplier F U c L) (hx : PredictableField F x)
    (ω : Ω) (hf : BTest φ) :
    (∫ p, potential a δ (slice c ω) p * slice x ω p * test D 0 S φ p ∂strip S) =
      tailRead a S U δ c x (endpoint D S φ) ω := by
  let w := weighted c x (endpoint D S φ) ω
  have hm : Measurable (fun p => potential a δ (slice c ω) p * slice x ω p * test D 0 S φ p) :=
    (((slice_meas (show Pred F c from hc.pred) ω).const_mul (tail a δ)).mul
      (slice_meas (show Pred F x from hx) ω)).mul (test_bt D le_rfl S hf).1
  have hzero (p : ℝ≥0 × ℝ) (hp : p ∉ ((univ : Set ℝ≥0) ×ˢ U)) : w p = 0 := by
    have hz := hc.supp p.1 ω p.2 (fun hy => hp ⟨trivial,hy⟩)
    simp [w,weighted,scalarRead,backward,hz]
  have he : (∫ p, w p ∂box S U) = ∫ p, w p ∂box S univ := by
    rw [← restrict_box S hU]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hmap : (box S univ).map liftPoint = strip S := real_time_strip S
  change _ = tail a δ * ∫ p, w p ∂box S U
  rw [he,← hmap,integral_map lift_meas.aemeasurable hm.aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [box_strict S] with p hp
  have eq : test D 0 S φ (liftPoint p) = endpoint D S φ p := endpoint_past D φ p hp
  rw [eq]
  simp only [w,weighted,scalarRead,backward,smul_eq_mul,potential,slice,liftPoint,
    Prod.map,Real.toNNReal_coe,id_eq]
  ring

def frozenRead (D : Dom) (Q : Measure Pt) (a : Index) (S : ℝ≥0) (U : Set ℝ)
    (δ : ℝ) (c x : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) (ω : Ω) :=
  (∫ q, trace D S φ q ∂Q) - tailRead a S U δ c x (endpoint D S φ) ω

theorem read_frozen [IsFiniteMeasure M] (D : Dom) (a : Index) (δ : ℝ)
    (hS : S ≤ T) (hU : MeasurableSet U) (hc : Multiplier F U c L)
    (hx : PredictableField F x) (ω : Ω) (hf : BTest φ) :
    read D M T S (potential a δ (slice c ω)) (slice x ω) φ =
      frozenRead D M a S U δ c x φ ω := by
  rw [read_negative D hS hf,potential_read D S a δ hU hc hx ω hf]
  rfl

theorem frozen_order [IsFiniteMeasure M] [IsFiniteMeasure N]
    (hδ : 0 < δ) (hs : Single D r T) (hs' : Single E r T) (hr : tail a δ * L ≤ r)
    (hU : MeasurableSet U) (hB : Bornology.IsBounded U) (hc : Multiplier F U c L)
    (hn : ∀ s ω z, 0 ≤ c s ω z) (hx : PredictableField F x) (hy : PredictableField F y)
    (hDE : nested D E) (hMN : M ≤ N) (ω : Ω)
    (hu : MemLp (slice x ω) 2 (Clock.spaceTime T))
    (hv : MemLp (slice y ω) 2 (Clock.spaceTime T))
    (h : Original D M T a δ (slice c ω) (slice x ω))
    (h' : Original E N T a δ (slice c ω) (slice y ω)) :
    (∀ᵐ p ∂box T univ, 0 ≤ x p.1 ω p.2 ∧ x p.1 ω p.2 ≤ y p.1 ω p.2) ∧
    ∀ S ≤ T, ∀ R ∈ ringSets, 0 ≤ frozenRead D M a S U δ c x (oneSet R) ω ∧
      frozenRead D M a S U δ c x (oneSet R) ω ≤ frozenRead E N a S U δ c y (oneSet R) ω := by
  have hm := slice_meas (show Pred F c from hc.pred) ω
  have hb : Range L (slice c ω) := fun p =>
    ⟨hn p.1.toNNReal ω p.2,(le_abs_self _).trans (hc.bound p.1.toNNReal ω p.2)⟩
  have hz : ∀ p : Pt, p.2 ∉ U → slice c ω p = 0 := fun p hp => hc.supp _ _ _ hp
  obtain ⟨ho,he⟩ := original_order hδ hs hs' hr hU hB hm hb hz hDE hMN
    (slice_meas (show Pred F x from hx) ω) (slice_meas (show Pred F y from hy) ω) hu hv h h'
  constructor
  · rw [← real_time_strip T] at ho
    filter_upwards [ae_of_ae_map lift_meas.aemeasurable ho] with p hp
    simpa only [liftPoint,Prod.map,slice,Real.toNNReal_coe,id_eq] using hp
  intro S hS R hR
  have ht := one_test (ring_meas hR)
  have ht' : ∀ y, 0 ≤ oneSet R y := fun y => indicator_nonneg (fun _ _ => zero_le_one) _
  have hr' := he S hS _ ht ht'
  rw [read_frozen D a δ hS hU hc hx ω ht,read_frozen E a δ hS hU hc hy ω ht] at hr'
  exact hr'

/-- A deterministic terminal identification for an arbitrary *given*
positive finite noise emission Q. Constructing Q from the physical PRM and
proving its mass formula belong to the finite-band jump argument. -/
theorem frozen_table [IsFiniteMeasure M] (D : Dom) (a : Index) (δ : ℝ)
    (S : ℝ≥0) (U : Set ℝ) (c x : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) (hf : BTest φ) :
    frozenRead D (table S ξ I ω + M) a S U δ c x φ ω =
      priorStart S (endpoint D S) ξ I φ ω + (∫ p, trace D S φ p ∂M) -
        tailRead a S U δ c x (endpoint D S φ) ω := by
  rw [frozenRead,integral_add_measure (bint (trace_bt D S hf)) (bint (trace_bt D S hf)),
    trace_table D S ξ I ω hf]

theorem frozen_raw {P : Measure Ω} [IsProbabilityMeasure P]
    (J : MarkedPRM a P F) [IsFiniteMeasure M] (D : Dom) (δ cap : ℝ)
    (S : ℝ≥0) (U : Set ℝ) (c x : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) (hf : BTest φ)
    (noise : (∫ q, trace D S φ q ∂M) = ∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ cap,
      p.2.2 * weighted c x (endpoint D S φ) ω (p.1,p.2.1) ∂J.N ω) :
    frozenRead D (table S ξ I ω + M) a S U δ c x φ ω =
      rawRead J S U δ cap (endpoint D S φ) c x
        (priorStart S (endpoint D S) ξ I φ) ω := by
  rw [frozen_table D a δ S U c x ξ I ω hf,noise]
  rfl

end Unified.Theory11.BandClosure.A2
end
