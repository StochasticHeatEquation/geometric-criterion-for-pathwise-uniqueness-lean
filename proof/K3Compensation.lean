import K3Usual
import Unified.StableEquation

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory10 Group13.Band
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m}

def debt (B : Window a) (g : Point → ℝ) (t : ℝ≥0) :=
  ∫ p in {p : Point | p.1 ≤ t}, g p ∂(intensity a).restrict B.carrier

def partialDebt (B : Window a) (g : Point → ℝ) (n : ℕ) (t : ℝ≥0) :=
  ∫ p in (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t},
    clipMark n (g p) ∂(intensity a).restrict B.carrier

theorem debt_limit (B : Window a) {g : Point → ℝ} (mg : Measurable g)
    (ig : IntegrableOn g B.carrier (intensity a)) (t : ℝ≥0) :
    Tendsto (fun n => partialDebt B g n t) atTop (𝓝 (debt B g t)) := by
  let S := {p : Point | p.1 ≤ t}
  have ms : MeasurableSet S := measurable_fst measurableSet_Iic
  let ν := ((intensity a).restrict B.carrier).restrict S
  let G (n : ℕ) := (exhaustion a n).carrier.indicator (fun p => clipMark n (g p))
  have eq (n : ℕ) : partialDebt B g n t = ∫ p, G n p ∂ν := by
    unfold G ν
    rw [integral_indicator (exhaustion a n).measurable,
      Measure.restrict_restrict (exhaustion a n).measurable]
    rfl
  simp_rw [eq]
  have i : Integrable g ν := ig.integrableOn
  refine tendsto_integral_of_dominated_convergence (fun p => ‖g p‖) ?_ i.norm ?_ ?_
  · intro n
    have mc : Measurable (fun p => clipMark n (g p)) := by unfold clipMark; fun_prop
    exact (mc.indicator (exhaustion a n).measurable).aestronglyMeasurable
  · intro n
    filter_upwards with p
    by_cases h : p ∈ (exhaustion a n).carrier
    · unfold G
      rw [indicator_of_mem h,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
      have hn := Nat.cast_nonneg (α:=ℝ) n
      exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (g p)]) (neg_abs_le _)),
        max_le (by linarith [abs_nonneg (g p)]) ((min_le_right _ _).trans (le_abs_self _))⟩
    · unfold G
      rw [indicator_of_notMem h,norm_zero]
      exact norm_nonneg _
  · filter_upwards with p
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ k, spanningSets (intensity a) k by
      rw [iUnion_spanningSets]; exact mem_univ _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |g p|)] with n hn hn'
    have h : p ∈ (exhaustion a n).carrier := monotone_spanningSets _ hn hk
    unfold G
    rw [indicator_of_mem h,clipMark,min_eq_right (abs_le.mp hn').2,max_eq_right (abs_le.mp hn').1]

theorem primitive_split (D : MarkedPRM a P F) (B : Window a)
    [IsProbabilityMeasure Q] (R : Restricted a B.carrierᶜ Q F) (hN : R.N = D.N)
    {g k : Ω × Point → ℝ} (mg : ∀ ω, Measurable (fun p => g (ω,p)))
    (hk : ∀ ω p, p ∉ B.carrier → k (ω,p) = g (ω,p))
    {ω : Ω} (hw : ω ∈ absent D B) (n : ℕ) (t : ℝ≥0) :
    primitive a (D.N ω) (fun p => g (ω,p)) n t =
      R.approx k n t ω - partialDebt B (fun p => g (ω,p)) n t := by
  let A := (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t}
  have ma : MeasurableSet A := (exhaustion a n).measurable.inter (measurable_fst measurableSet_Iic)
  let K := fun p => clipMark n (k (ω,p))
  let G := fun p => clipMark n (g (ω,p))
  have e (ν : Measure Point) :
      (∫ p in A, K p ∂ν.restrict B.carrierᶜ) = ∫ p in A, G p ∂ν.restrict B.carrierᶜ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem B.measurable.compl)] with p h
    simp only [K,G,hk ω p h]
  have no : (D.N ω).restrict B.carrierᶜ = D.N ω :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hw)
  have hi : Integrable G ((intensity a).restrict A) :=
    clipMark_integrable (ne_top_of_le_ne_top (exhaustion a n).finite
      (measure_mono inter_subset_left)) (mg ω) n
  have c := integral_add_compl B.measurable hi
  rw [Measure.restrict_restrict B.measurable,Measure.restrict_restrict B.measurable.compl,
    inter_comm B.carrier A,inter_comm B.carrierᶜ A] at c
  change (∫ p in A, G p ∂D.N ω) - (∫ p in A, G p ∂intensity a) =
    ((∫ p in A, K p ∂(R.N ω).restrict B.carrierᶜ) -
     (∫ p in A, K p ∂(intensity a).restrict B.carrierᶜ)) -
     (∫ p in A, G p ∂(intensity a).restrict B.carrier)
  rw [hN,e,e,no,Measure.restrict_restrict ma,Measure.restrict_restrict ma,← c]
  ring

theorem point_limit {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ᶠ n in atTop, |f n - x| ≤ (1/2:ℝ)^n) :
    Tendsto f atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  simpa only [Real.norm_eq_abs] using h

theorem compensated_all (D : MarkedPRM a P F) (B : Window a)
    [IsProbabilityMeasure Q] (hq : Q ≪ P) (ha : ∀ᵐ ω ∂Q, ω ∈ absent D B)
    (R : Restricted a B.carrierᶜ Q F) (hN : R.N = D.N)
    {g k : Ω × Point → ℝ} (mg : ∀ ω, Measurable (fun p => g (ω,p)))
    (hk : ∀ ω p, p ∉ B.carrier → k (ω,p) = g (ω,p))
    (ig : ∀ᵐ ω ∂Q, IntegrableOn (fun p => g (ω,p)) B.carrier (intensity a))
    {I J : ℝ≥0 → Ω → ℝ} (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hj : R.Integral k J) :
    ∀ᵐ ω ∂Q, ∀ t, I t ω = J t ω - debt B (fun p => g (ω,p)) t := by
  have step (T : ℝ≥0) : ∀ᵐ ω ∂Q, ∀ t ≤ T,
      I t ω = J t ω - debt B (fun p => g (ω,p)) t := by
    let X := fun n t ω => primitive a (D.N ω) (fun p => g (ω,p)) n t
    obtain ⟨j,hj',hl⟩ := ucp_subsequence (f:=X) (g:=I) (hi T)
    obtain ⟨l,hl',hm⟩ := ucp_subsequence (P:=Q) (T:=T)
      (f:=fun n => R.approx k (j n)) (g:=J)
      (fun ε hε => (hj T ε hε).comp hj'.tendsto_atTop)
    filter_upwards [ha,ig,hq.ae_le hl,hm] with ω hw i h1 h2
    intro t ht
    have x := (point_limit (f:=fun n => X (j n) t ω) (x:=I t ω)
      (h1.mono fun n hn => hn t ht)).comp hl'.tendsto_atTop
    have y := point_limit (f:=fun n => R.approx k (j (l n)) t ω) (x:=J t ω)
      (h2.mono fun n hn => hn t ht)
    have z := (debt_limit B (mg ω) i t).comp (hj'.tendsto_atTop.comp hl'.tendsto_atTop)
    apply tendsto_nhds_unique x
    exact (y.sub z).congr' (Eventually.of_forall fun n =>
      (primitive_split D B R hN mg hk hw (j (l n)) t).symm)
  filter_upwards [ae_all_iff.mpr fun n : ℕ => step n] with ω hw
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hw n t hn.le

#print axioms compensated_all
#print axioms debt_limit
#print axioms primitive_split
end SHEUnified.K3.Cut