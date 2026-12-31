import DS5Selector
import DS5Moments

/-! Conditional Campbell for the value at the actual first point,
    including its original mark. Finiteness of the untruncated intensity
    read implies integrability of both random reads in the result. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace Unified.Theory09
open scoped NNReal ENNReal
namespace DS5.First
set_option maxHeartbeats 1600000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (W : Window a)
  {v : Ω × Point → ℝ}

def read (v : Ω × Point → ℝ) :=
  (present D W).indicator (fun ω => v (ω,site D W ω))

def cost (T : ℝ≥0) (v : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p in clipped W.carrier (cap (D.N ω) W.carrier T), v (ω,p) ∂intensity a

def mask (W : Window a) (v : Ω × Point → ℝ) :=
  (Prod.snd ⁻¹' W.carrier).indicator v

theorem masked (hv : MarkedPredictable F v) : MarkedPredictable F (mask W v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : ℝ≥0 × Ω => z.1) := by
    apply measurable_of_Ioi
    intro t
    have h := measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=t)
      (s:=(univ : Set Ω)) MeasurableSet.univ
    have e : (fun z : ℝ≥0 × Ω => z.1) ⁻¹' Ioi t = Ioi t ×ˢ (univ : Set Ω) := by
      ext z
      simp only [mem_preimage,mem_prod,mem_univ,and_true]
    rw [e]
    exact h
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  unfold MarkedPredictable at hv ⊢
  exact Measurable.indicator hv (hm W.measurable)

theorem mask_eq (v : Ω × Point → ℝ) (ω : Ω) :
    (fun p => mask W v (ω,p)) = W.carrier.indicator (fun p => v (ω,p)) := by
  funext p
  by_cases hp : p ∈ W.carrier <;> simp [mask,hp]

theorem mask_bill (M : Ω → Measure Point) (θ : Ω → ℝ≥0) (v : Ω × Point → ℝ) (ω : Ω) :
    markBill M θ (fun x p => mask W v (x,p)) ω =
      ∫ p in clipped W.carrier (θ ω), v (ω,p) ∂M ω := by
  unfold markBill
  rw [mask_eq,integral_indicator W.measurable,Measure.restrict_restrict W.measurable]
  rfl

theorem bill_read {T : ℝ≥0} (ht : ∀ p ∈ W.carrier, p.1 ≤ T) (v : Ω × Point → ℝ) :
    markBill D.N (fun ω => cap (D.N ω) W.carrier T) (fun x p => mask W v (x,p))
      =ᵐ[P] read D W v := by
  filter_upwards [samples D W] with ω hω
  rw [mask_bill]
  by_cases hh : D.N ω W.carrier = 0
  · have e : D.N ω (clipped W.carrier (cap (D.N ω) W.carrier T)) = 0 :=
      measure_mono_null inter_subset_left hh
    have off : ω ∉ present D W := fun hn => hn hh
    rw [setIntegral_measure_zero _ e,read,indicator_of_notMem off]
  · have on : ω ∈ present D W := hh
    rw [stopped hω hh ht,integral_dirac,read,indicator_of_mem on] <;> rfl

theorem budget (hv : MarkedPredictable F v)
    (hi : Integrable v (P.prod ((intensity a).restrict W.carrier))) (θ : Ω → ℝ≥0) :
    (∫⁻ ω, ∫⁻ p in before (θ ω), ‖mask W v (ω,p)‖ₑ ∂intensity a ∂P) < ∞ := by
  have hf := hasFiniteIntegral_iff_eNorm.mp hi.2
  rw [lintegral_prod _ hv.measurable.eNorm.aemeasurable] at hf
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hf
  have e : (fun p => ‖mask W v (ω,p)‖ₑ) =
      W.carrier.indicator (fun p => ‖v (ω,p)‖ₑ) := by
    funext p
    by_cases hp : p ∈ W.carrier <;> simp [mask,hp]
  rw [e,lintegral_indicator W.measurable,Measure.restrict_restrict W.measurable]
  exact lintegral_mono_set inter_subset_left

theorem campbell [F.IsComplete P] {T : ℝ≥0} (ht : ∀ p ∈ W.carrier, p.1 ≤ T)
    (hv : MarkedPredictable F v)
    (hi : Integrable v (P.prod ((intensity a).restrict W.carrier))) :
    Integrable (read D W v) P ∧ Integrable (cost D W T v) P ∧
    P[read D W v | F 0] =ᵐ[P] P[cost D W T v | F 0] := by
  let θ := fun ω => cap (D.N ω) W.carrier T
  obtain ⟨hx,hy,he⟩ := DS5.Moments.conditional_bill D (masked W hv)
    (θ:=θ) (stopping_cap D W T) (T:=T) (fun ω => cap_le _ _ _) (budget W hv hi θ)
  have h1 := bill_read D W ht v
  have h2 : markBill (fun _ => intensity a) θ (fun x p => mask W v (x,p)) = cost D W T v :=
    funext (mask_bill W (fun _ => intensity a) θ v)
  rw [h2] at hy he
  exact ⟨hx.congr h1,hy,(condExp_congr_ae h1).symm.trans he⟩

/-- The power of the very same first read, with zero on an empty band. -/
theorem read_pow (v : Ω × Point → ℝ) {q : ℝ} (hq : 0 < q) :
    (fun ω => (read D W v ω)^q) = read D W (fun x => v x^q) := by
  funext ω
  by_cases hx : ω ∈ present D W <;> simp [read,hx,Real.zero_rpow hq.ne']

theorem campbell_pair [F.IsComplete P] {T : ℝ≥0} (ht : ∀ p ∈ W.carrier, p.1 ≤ T)
    (hv : MarkedPredictable F v) {q : ℝ} (hq : 0 < q)
    (h1 : Integrable v (P.prod ((intensity a).restrict W.carrier)))
    (h2 : Integrable (fun x => (v x)^q) (P.prod ((intensity a).restrict W.carrier))) :
    Integrable (read D W v) P ∧ Integrable (fun ω => (read D W v ω)^q) P ∧
    Integrable (cost D W T v) P ∧ Integrable (cost D W T (fun x => v x^q)) P ∧
    P[read D W v | F 0] =ᵐ[P] P[cost D W T v | F 0] ∧
    P[(fun ω => (read D W v ω)^q) | F 0] =ᵐ[P]
      P[cost D W T (fun x => v x^q) | F 0] := by
  rw [read_pow D W v hq]
  have hp : MarkedPredictable F (fun x => v x^q) := Measurable.pow_const hv q
  obtain ⟨i,j,e⟩ := campbell D W ht hv h1
  obtain ⟨i',j',e'⟩ := campbell D W ht hp h2
  exact ⟨i,i',j,j',e,e'⟩

#print axioms masked
#print axioms bill_read
#print axioms budget
#print axioms campbell
#print axioms campbell_pair
end DS5.First
