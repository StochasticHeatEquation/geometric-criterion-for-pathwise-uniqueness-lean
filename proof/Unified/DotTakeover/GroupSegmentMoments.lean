import Unified.Local18.DyadicClock
import Unified.Local18.TailGrid

/- A real conditional tail on every event of the past controls all
   lower powers. Restrict the law to that event before applying the
   geometric summation lemma of Local18. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
variable {Ω : Type*} {a : MeasurableSpace Ω} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {p q C x : ℝ}

def price (C p q : ℝ) := (1 + C*(2:ℝ)^p) * (1 - (2:ℝ)^(q-p))⁻¹

def layer (X : Ω → ℝ) (q : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | n+1 => {w | (2:ℝ)^n < X w}.indicator (fun _ => ((2:ℝ)^(n+1))^q)

omit m in
theorem layers_cover {w : Ω} (hq : 0 < q) (hx : 0 ≤ X w) :
    ∃ n, X w ^ q ≤ layer X q n w := by
  classical
  have h : ∃ n : ℕ, X w ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (X w) (by norm_num : (1:ℝ)<2)
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find h,?_⟩
  have e := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he,pow_zero] at e
    simpa [layer] using Real.rpow_le_rpow hx e hq.le
  | succ n =>
    rw [he] at e
    have h' : (2:ℝ)^n < X w := lt_of_not_ge (Nat.find_min h (show n < Nat.find h by omega))
    rw [layer,indicator_of_mem (show w ∈ {y | (2:ℝ)^n < X y} from h')]
    exact Real.rpow_le_rpow hx e hq.le

theorem dyadic_product (p q : ℝ) (n : ℕ) :
    ((2:ℝ)^n)^(-p) * ((2:ℝ)^(n+1))^q = (2:ℝ)^p * ((2:ℝ)^(q-p))^(n+1) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  push_cast
  ring_nf

theorem moment_on (hX : Measurable X) (hx : ∀ w, 0 ≤ X w)
    (hc : 0 ≤ C) (hq : 0 < q) (hp : q < p) {G : Set Ω} (hG : MeasurableSet G)
    (ht : ∀ x : ℝ, 1 ≤ x → Q.real ({w | x < X w} ∩ G) ≤ C * x^(-p) * Q.real G) :
    Integrable (fun w => X w ^ q) (Q.restrict G) ∧
    (∫ w in G, X w ^ q ∂Q) ≤ Q.real G * price C p q := by
  let R := (2:ℝ)^(q-p)
  let A := Q.real G * (1+C*(2:ℝ)^p)
  have hr : 0 ≤ R := by unfold R; positivity
  have hs : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hp)
  have hA : 0 ≤ A := by unfold A; positivity
  have hE (n : ℕ) : MeasurableSet {w | (2:ℝ)^n < X w} := measurableSet_lt measurable_const hX
  have hu (n : ℕ) : 0 ≤ᵐ[Q.restrict G] layer X q n := by
    apply ae_of_all
    intro w
    cases n with
    | zero => exact zero_le_one
    | succ n =>
      rw [layer]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hi (n : ℕ) : Integrable (layer X q n) (Q.restrict G) := by
    cases n with
    | zero => exact integrable_const _
    | succ n => exact (integrable_const _).indicator (hE n)
  have cost (n : ℕ) : (∫ w in G, layer X q n w ∂Q) ≤ A * R^n := by
    cases n with
    | zero =>
      simp only [layer,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one,pow_zero]
      exact le_mul_of_one_le_right measureReal_nonneg (le_add_of_nonneg_right (by positivity))
    | succ n =>
      simp only [layer]
      rw [integral_indicator_const _ (hE n),smul_eq_mul,measureReal_restrict_apply' hG]
      refine (mul_le_mul_of_nonneg_right (ht _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
        (by positivity : 0 ≤ ((2:ℝ)^(n+1))^q)).trans ?_
      calc
        _ = Q.real G * (C * (((2:ℝ)^n)^(-p) * ((2:ℝ)^(n+1))^q)) := by ring
        _ = Q.real G * (C * (2:ℝ)^p) * R^(n+1) := by rw [dyadic_product]; unfold R; ring
        _ ≤ A * R^(n+1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) measureReal_nonneg)
          (pow_nonneg hr _)
  rw [price,← mul_assoc]
  exact Local18.covered_budget hA hr hs
    (ae_of_all _ fun w => Real.rpow_nonneg (hx w) _)
    (hX.pow_const q).aestronglyMeasurable hu hi
    (ae_of_all _ fun w => layers_cover hq (hx w)) cost

theorem tail_conditional (ha : a ≤ m) (hX : Measurable X) (x b : ℝ)
    (he : ∀ G, MeasurableSet[a] G → Q.real ({w | x < X w} ∩ G) ≤ b * Q.real G) :
    Q[({w | x < X w}.indicator (fun _ => (1:ℝ))) | a] ≤ᵐ[Q] fun _ => b := by
  have hs : MeasurableSet {w | x < X w} := measurableSet_lt measurable_const hX
  refine Local18.Backward.cond_of_events ha ((integrable_const _).indicator hs)
    (integrable_const _) measurable_const (fun G hG => ?_)
  rw [integral_indicator_const _ hs,measureReal_restrict_apply' (ha _ hG),
    integral_const,measureReal_restrict_apply_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
  exact he G hG

theorem event_of_conditional (ha : a ≤ m) {E G : Set Ω}
    (hE : MeasurableSet E) (hG : MeasurableSet[a] G) {b : ℝ}
    (h : Q[E.indicator (fun _ => (1:ℝ)) | a] ≤ᵐ[Q] fun _ => b) :
    Q.real (E ∩ G) ≤ b * Q.real G := by
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) Q := (integrable_const _).indicator hE
  have e : (∫ w in G, Q[E.indicator (fun _ => (1:ℝ)) | a] w ∂Q) ≤ (∫ _ in G, b ∂Q) :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const _) (ae_restrict_of_ae h)
  rw [setIntegral_condExp ha hi hG,integral_indicator_const _ hE,
    measureReal_restrict_apply' (ha _ hG),integral_const,measureReal_restrict_apply_univ,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at e
  exact e

theorem moment_conditional (ha : a ≤ m) (hX : Measurable X) (hx : ∀ w, 0 ≤ X w)
    (hc : 0 ≤ C) (hq : 0 < q) (hp : q < p)
    (he : ∀ x : ℝ, 1 ≤ x → ∀ G, MeasurableSet[a] G →
      Q.real ({w | x < X w} ∩ G) ≤ C * x^(-p) * Q.real G) :
    Integrable (fun w => X w ^ q) Q ∧
    Q[fun w => X w ^ q | a] ≤ᵐ[Q] fun _ => price C p q := by
  have h (G : Set Ω) (hG : MeasurableSet[a] G) :=
    moment_on (Q:=Q) (G:=G) hX hx hc hq hp (ha _ hG) (fun x hx => he x hx G hG)
  have hi := (h _ MeasurableSet.univ).1
  rw [Measure.restrict_univ] at hi
  refine ⟨hi,Local18.Backward.cond_of_events ha hi (integrable_const _)
    measurable_const (fun G hG => ?_)⟩
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
  exact (h G hG).2

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.moment_conditional
#print axioms Unified.DotTakeover.Segment.tail_conditional
