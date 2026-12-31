import L10A2.Order
import Unified.Theory10.BandRaw
import SHEUnified.R2.SupportedRemoval

/-! The original stable tail and integral signs. No law of the point process is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

open Unified.Stable Unified.Couple.Lip SHEUnified.R2
variable {δ L : ℝ} {U : Set ℝ} {a : Index} {S : ℝ≥0}

def tail (a : Index) (δ : ℝ) := ∫ z in Ioi δ, z ∂marks a

theorem tail_nn (a : Index) (hδ : 0 < δ) : 0 ≤ tail a δ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact hδ.le.trans (le_of_lt hz)

def potential (a : Index) (δ : ℝ) (b : Pt → ℝ) (p : Pt) := tail a δ * b p

theorem actual_bounds (hδ : 0 < δ) (hm : Measurable b) (hb : Range L b)
    (hr : tail a δ * L ≤ r) :
    0 ≤ r ∧ BTest (potential a δ b) ∧ Range r (potential a δ b) := by
  have hL := (hb 0).1.trans (hb 0).2
  have hz := tail_nn a hδ
  have hp : Range r (potential a δ b) := fun p =>
    ⟨mul_nonneg hz (hb p).1,(mul_le_mul_of_nonneg_left (hb p).2 hz).trans hr⟩
  exact ⟨(mul_nonneg hz hL).trans hr,⟨hm.const_mul _,r, fun p => by
    rw [Real.norm_of_nonneg (hp p).1]; exact (hp p).2⟩,hp⟩

theorem product_int (hU : MeasurableSet U) (hB : Bornology.IsBounded U)
    (hb : BTest b) (hz : ∀ p : Pt, p.2 ∉ U → b p = 0) (hu : MemLp u 2 (strip T)) :
    Integrable (fun p => b p * u p) (strip T) := by
  let A := (univ : Set ℝ) ×ˢ U
  have ma : MeasurableSet A := MeasurableSet.univ.prod hU
  have he : (strip T).restrict A = (times T).prod (volume.restrict U) := by
    unfold strip A
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict U) :=
    isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have : IsFiniteMeasure ((strip T).restrict A) := by rw [he]; infer_instance
  have h : Integrable (fun p => b p * u p) ((strip T).restrict A) := by
    have hi := (hu.mono_measure (show (strip T).restrict A ≤ strip T from
      Measure.restrict_le_self)).integrable one_le_two
    exact (bmul hi hb).congr (ae_of_all _ fun p => mul_comm _ _)
  have eq : A.indicator (fun p => b p * u p) = fun p => b p * u p := by
    funext p
    by_cases hp : p ∈ A
    · exact indicator_of_mem hp _
    rw [indicator_of_notMem hp,hz p (fun hy => hp ⟨trivial,hy⟩),zero_mul]
  have hi := (integrable_indicator_iff ma).mpr h
  rw [eq] at hi
  exact hi

def Original (D : Dom) (M : Measure Pt) (T : ℝ≥0) (a : Index) (δ : ℝ)
    (b u : Pt → ℝ) : Prop :=
  u =ᵐ[strip T] fun p => start D 0 M p -
    tail a δ * flow D 0 (strip T) (fun q => b q * u q) p

theorem original_iff : Original D M T a δ b u ↔ Negative D M T (potential a δ b) u := by
  have he (p : Pt) :
      flow D 0 (strip T) (fun q => potential a δ b q * u q) p =
        tail a δ * flow D 0 (strip T) (fun q => b q * u q) p := by
    simp only [flow,potential,mul_assoc,integral_const_mul]
  simp only [Original,Negative,he]

theorem recover_int [IsFiniteMeasure M] (hU : MeasurableSet U) (hB : Bornology.IsBounded U)
    (hb : BTest b) (hz : ∀ p : Pt, p.2 ∉ U → b p = 0) (hm : Measurable u)
    (hu : MemLp u 2 (strip T)) (h : Original D M T a δ b u) :
    Integrable u (strip T) := by
  apply negative_int (original_iff.mp h) ((hb.1.const_mul _).mul hm)
  have hi := (product_int hU hB hb hz hu).const_mul (tail a δ)
  exact hi.congr (ae_of_all _ fun p => (mul_assoc _ _ _).symm)

theorem original_duhamel [IsFiniteMeasure M] (hδ : 0 < δ) (hs : Single D r T)
    (hr : tail a δ * L ≤ r) (hb : Measurable b) (hc : Range L b)
    (hm : Measurable u) (hu : Integrable u (strip T)) :
    Original D M T a δ b u ↔ Mild D M T r (potential a δ b) u := by
  obtain ⟨hr',hp,_⟩ := actual_bounds hδ hb hc hr
  rw [original_iff]
  exact duhamel hs hr' hp hm hu

/-- Fixed paths. The assumptions on the multiplier are precisely the
pathwise ones, including bounded spatial support. Only L² is needed here. -/
theorem original_order [IsFiniteMeasure M] [IsFiniteMeasure N]
    (hδ : 0 < δ) (hs : Single D r T) (hs' : Single E r T) (hr : tail a δ * L ≤ r)
    (hU : MeasurableSet U) (hB : Bornology.IsBounded U) (hb : Measurable b)
    (hc : Range L b) (hz : ∀ p : Pt, p.2 ∉ U → b p = 0)
    (hDE : nested D E) (hMN : M ≤ N)
    (hm : Measurable u) (hn : Measurable v) (hu : MemLp u 2 (strip T))
    (hv : MemLp v 2 (strip T)) (h : Original D M T a δ b u) (h' : Original E N T a δ b v) :
    (∀ᵐ p ∂Clock.spaceTime T, 0 ≤ u p ∧ u p ≤ v p) ∧
    ∀ S : ℝ≥0, S ≤ T → ∀ φ : ℝ → ℝ, BTest φ → (∀ y, 0 ≤ φ y) →
      0 ≤ read D M T S (potential a δ b) u φ ∧
      read D M T S (potential a δ b) u φ ≤ read E N T S (potential a δ b) v φ := by
  obtain ⟨hr',hp,hrange⟩ := actual_bounds hδ hb hc hr
  have hc' : BTest b := ⟨hb,L,fun p => by
    rw [Real.norm_of_nonneg (hc p).1]; exact (hc p).2⟩
  have hi := recover_int hU hB hc' hz hm hu h
  have hj := recover_int hU hB hc' hz hn hv h'
  have he := (mild_weak le_rfl hp hm hi).mp (negative_iff.mp (original_iff.mp h))
  have he' := (mild_weak le_rfl hp hn hj).mp (negative_iff.mp (original_iff.mp h'))
  have ho := ordered hr' hp hrange hDE hMN hm hn hi hj
    ((weak_iff hs hr' hp hi).mp he) ((weak_iff hs' hr' hp hj).mp he')
  exact ⟨ho,fun _ hS _ hf hnn => read_order hs hs' hr' hp hrange hDE hMN hi hj he he' ho hS hf hnn⟩

def endpoint : Dom → ℝ≥0 → (ℝ → ℝ) → (ℝ≥0 × ℝ) → ℝ
  | none, S, φ => heatTest S φ
  | some V, S, φ => V.test Wiener S φ

theorem endpoint_past (D : Dom) (φ : ℝ → ℝ) (p : ℝ≥0 × ℝ) (h : p.1 < S) :
    test D 0 S φ ((p.1:ℝ),p.2) = endpoint D S φ p := by
  have he : 0 ≤ (p.1:ℝ) ∧ (p.1:ℝ) < S := ⟨p.1.coe_nonneg,NNReal.coe_lt_coe.mpr h⟩
  cases D with
  | none =>
    simp only [test,k,ite_eq_left he,row,neg_zero,zero_mul,Real.exp_zero,one_mul,
      endpoint,heatTest,ite_eq_right h.ne,backwardTest]
  | some V =>
    rw [endpoint,Window.test_density V Wiener Wiener_brownian h]
    simp only [test,k,ite_eq_left he,row,neg_zero,zero_mul,Real.exp_zero,one_mul,Window.lag]

def now (D : Dom) (S : ℝ≥0) (φ : ℝ → ℝ) : Pt → ℝ :=
  (Prod.fst ⁻¹' {(S:ℝ)} ∩ Prod.snd ⁻¹' (area D).V).indicator (fun q => φ q.2)

def trace (D : Dom) (S : ℝ≥0) (φ : ℝ → ℝ) (q : Pt) :=
  test D 0 S φ q + now D S φ q

theorem now_bt (D : Dom) (S : ℝ≥0) (hf : BTest φ) : BTest (now D S φ) := by
  obtain ⟨hm,C,hc⟩ := hf
  let A : Set Pt := Prod.fst ⁻¹' {(S:ℝ)} ∩ Prod.snd ⁻¹' (area D).V
  have ma : MeasurableSet A := (measurable_fst (measurableSet_singleton _)).inter
    (measurable_snd (area D).opened.measurableSet)
  refine ⟨(hm.comp measurable_snd).indicator ma,C,fun p => ?_⟩
  change ‖A.indicator (fun q : Pt => φ q.2) p‖ ≤ _
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp]
    exact hc p.2
  rw [indicator_of_notMem hp,norm_zero]
  exact (norm_nonneg _).trans (hc 0)

theorem trace_bt (D : Dom) (S : ℝ≥0) (hf : BTest φ) : BTest (trace D S φ) := by
  unfold trace
  simpa only [one_mul] using comb (test_bt D le_rfl S hf) (now_bt D S hf) 1

theorem trace_pulse (D : Dom) (S s : ℝ≥0) (φ : ℝ → ℝ) (x : ℝ) :
    trace D S φ ((s:ℝ),x) = if s ≤ S then endpoint D S φ (s,x) else 0 := by
  unfold trace
  rcases lt_trichotomy s S with h|h|h
  · rw [endpoint_past D φ (s,x) h,ite_eq_left h.le]
    have hs := (NNReal.coe_lt_coe.mpr h).ne
    simp [now,hs]
  · subst s
    rw [test_zero D 0 (q := ((S:ℝ),x)) (t := (S:ℝ)) (by simp),ite_eq_left le_rfl,zero_add]
    cases D with
    | none => simp [now,area,whole,endpoint,heatTest]
    | some V =>
      by_cases hx : x ∈ V.V <;> simp [now,area,endpoint,Window.test,hx]
  have hs := NNReal.coe_lt_coe.mpr h
  rw [test_zero D 0 (q := ((s:ℝ),x)) (t := (S:ℝ)) (fun e => hs.not_gt e.2),ite_eq_right h.not_ge]
  simp [now,hs.ne']

theorem read_negative [IsFiniteMeasure M] (D : Dom) (hS : S ≤ T) (hf : BTest φ) :
    read D M T S b u φ =
      (∫ q, trace D S φ q ∂M) - ∫ p, b p * u p * test D 0 S φ p ∂strip S := by
  have he (p : Pt) : weight 0 b u p * test D 0 S φ p =
      -(b p * u p * test D 0 S φ p) := by unfold weight; ring
  have hc : (∫ p, b p * u p * test D 0 S φ p ∂strip T) =
      ∫ p, b p * u p * test D 0 S φ p ∂strip S :=
    time_cut hS _ (fun p hp => by rw [test_zero D 0 hp,mul_zero])
  have hg : (∫ q, trace D S φ q ∂M) =
      (∫ q, test D 0 S φ q ∂M) + diagonal D M S φ :=
    integral_add (bint (test_bt D le_rfl S hf)) (bint (now_bt D S hf))
  unfold read observed rhs act
  simp_rw [he]
  rw [integral_neg,hc,hg]
  ring

end Unified.Theory11.BandClosure.A2
end
