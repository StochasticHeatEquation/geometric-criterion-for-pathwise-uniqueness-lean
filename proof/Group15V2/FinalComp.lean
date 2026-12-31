import Group15V2.Solution
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline
set_option maxHeartbeats 500000
variable {H : Set ℝ} {d : ℝ} (p : Scheme) {β σ : Start}

theorem outside_step (u : Profile) (t x : ℝ) (hx : x ∉ H) (β : Start) (d : ℝ) :
    step (kernel (weight H d p.C) (t,x)) univ p.n p.ξ p.γ p.c p.C
      (start H d p.C β (t,x)) u = 0 := by
  have e : weight H d p.C (t,x) = 0 := by
    funext q
    simp [weight,killed,hx]
  simp [step,kernel,e,start,hx]

theorem positive_order (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (le : β.toMeasure ≤ σ.toMeasure)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ solution H d p β (t,x) ∧ solution H d p β (t,x) ≤ p.flow σ t x := by
  have h : solution H d p β (t,x) ∈ Icc 0 (full p σ (t,x)) :=
    ((solve (β:=β) (σ:=σ) p hu side hb le).2 (t,x)).1
  have he : full p σ (t,x) = p.flow σ t x := max_eq_right (p.nonneg ht x σ)
  rw [he] at h
  exact h

theorem outside (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (t x : ℝ) (hx : x ∉ H) :
    solution H d p β (t,x) = 0 :=
  (((solve (β:=β) (σ:=β) p hu side hb le_rfl).2 (t,x)).2.2).trans
    (outside_step p (solution H d p β) t x hx β d)

theorem order_mass (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => solution H d p β (t,x)) ∧
    (∫ x, solution H d p β (t,x)) ≤ β.toMeasure.real univ ∧
    ∀ x, 0 ≤ solution H d p β (t,x) ∧ (x ∉ H → solution H d p β (t,x) = 0) ∧
      ∀ σ : Start, β.toMeasure ≤ σ.toMeasure → solution H d p β (t,x) ≤ p.flow σ t x := by
  have h := positive_order (β:=β) (σ:=β) p hu side hb le_rfl ht
  have mv : Measurable (fun x => solution H d p β (t,x)) :=
    (solve (β:=β) (σ:=β) p hu side hb le_rfl).1.comp
      (f:=fun x : ℝ => (t,x)) (measurable_const.prodMk measurable_id)
  have hi := mass_via_full p β ht (fun x => solution H d p β (t,x)) mv
    (fun x => (h x).1) (fun x => (h x).2)
  exact ⟨hi.1,hi.2,fun x => ⟨(h x).1,outside p hu side hb t x,fun ν le =>
    (positive_order (β:=β) (σ:=ν) p hu side hb le ht x).2⟩⟩

#print axioms order_mass

end Group15V2.Halfline

end
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

open SHEClosed.Actual SHEClosed.Actual.Driven
def powerScheme {δ : Stable.Index} {n : ℕ} (L : Limit.Layer δ n)
    (hn : 2 ≤ n) {γ : ℝ} (hg : γ ∈ Icc (0:ℝ) 1) : Scheme :=
  recipe L (.power (α:=δ.val)) (by omega) hg

theorem power_comparison {δ : Stable.Index} {n : ℕ} (L : Limit.Layer δ n)
    (hn : 2 ≤ n) {γ : ℝ} (hg : γ ∈ Icc (0:ℝ) 1)
    {H : Set ℝ} {d : ℝ} (side : H = Ioi d ∨ H = Iio d) :
    let p := powerScheme L hn hg
    Measurable (Function.uncurry (solution H d p)) ∧
    ∀ β : Start, (∀ᵐ y ∂β.toMeasure, y ∈ H) → ∀ t : ℝ, 0 < t →
      Integrable (fun x => solution H d p β (t,x)) ∧
      (∫ x, solution H d p β (t,x)) ≤ β.toMeasure.real univ ∧
      ∀ x, 0 ≤ solution H d p β (t,x) ∧ (x ∉ H → solution H d p β (t,x) = 0) ∧
        ∀ σ : Start, β.toMeasure ≤ σ.toMeasure → solution H d p β (t,x) ≤ p.flow σ t x := by
  have oh : IsOpen H := by rcases side with rfl|rfl <;> first | exact isOpen_Ioi | exact isOpen_Iio
  exact ⟨measurable_solution (d:=d) (powerScheme L hn hg) oh, fun _ hb _ ht =>
    order_mass (powerScheme L hn hg) rfl side hb ht⟩

#print axioms power_comparison
end Group15V2.Halfline

end
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

theorem image_loss {H : Set ℝ} (mh : MeasurableSet H) (d : ℝ) (p : Scheme)
    {v : Profile} (mv : Measurable v) (t : ℝ) {x : ℝ} (hx : x ∈ H) :
    let b := fun r y => cutoff H p.n p.ξ p.γ y (v (r,y))
    (∫ r in Ioo 0 t, ∫ y, killed H d (t-r) x y *
       cutoff univ p.n p.ξ p.γ y (v (r,y))) =
      loss b t x - loss b t (2*d-x) := by
  intro b
  have hb : Strip b := by
    refine ⟨(measurable_cutoff mh p.n p.ξ p.γ).comp (f:=fun q : Plane => (q.2,v q)) (measurable_snd.prodMk mv),
      fun _ => ⟨p.n^p.γ,fun r _ y => ?_⟩⟩
    have hg := cutoff_bounds H p.radius p.shift.le p.power.1 p.power.2 y (v (r,y))
    refine ((Real.norm_of_nonneg hg.1).trans_le hg.2).trans ?_
    by_cases hy : y ∈ Icc (-p.n) p.n
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact Real.rpow_nonneg p.radius _
  rw [loss,loss,← integral_sub (hb.time t x) (hb.time t (2*d-x))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [smoothed,smoothed,← integral_sub (hb.space t x r hr) (hb.space t (2*d-x) r hr)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ H
  · by_cases h : -p.n ≤ y ∧ y ≤ p.n <;> simp [b,killed,hx,hy,cutoff,indicator,sub_mul,h]
  · simp [b,killed,hx,hy,cutoff,indicator]

#print axioms image_loss
end Group15V2.Halfline
