import Unified.ResolveInsert

/-! At any probe near the supremum of the penalized difference,
the nonlinear term is controlled by the deficit. The estimate is uniform
in the shape and height of the unheated probe. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

variable {P Q : Law} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {a j q C η S d θ c L w : ℝ}

theorem rate_cut (g k : Probe) (hP : Envelope P q C) (hQ : Envelope Q q C)
    (hη : 0 ≤ η) (hs : ∀ r, level P Q η r ≤ S) (hj : 1 ≤ j)
    (hq : j ≤ q) (hd : 0 ≤ d) (l : CutLaw j q d)
    (hc : 0 < c) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (h : ∀ x, c * k.f x ≤ θ * g.f x)
    (he : 2*θ*l.b*C + d*C ≤ η*exp (-g.mass)/2) :
    rate P g k j - rate Q g k j ≤
      (l.ν.real univ * k.mass + l.b/c) * (S-level P Q η g) := by
  have hi := insert_rate g k hP hQ hη hs hj hq hd l
  have hr := remove_bound hP hQ (hj.trans hq) hη hs hc ht ht' h
  have ht₀ := mul_le_mul_of_nonneg_right hr l.drift_nonneg
  rw [add_mul,div_mul_eq_mul_div, mul_comm (S-level P Q η g) l.b] at ht₀
  rw [add_mul,div_mul_eq_mul_div]
  linarith only [hi,ht₀,mul_le_mul_of_nonneg_right he k.mass_nonneg]

private theorem params (hC : 0 ≤ C) (hη : 0 < η) (L : ℝ)
    (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2) :
    ∃ (d : ℝ) (l : CutLaw j q d) (θ : ℝ), 0 < d ∧ 0 < θ ∧ θ ≤ 1/2 ∧
      2*θ*l.b*C + d*C ≤ η*exp (-L)/2 := by
  let d := min (1/2) (η*exp (-L)/(8*(C+1)))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨l⟩ := cutLaw_exists hj hq hq' hd (min_le_left ..)
  have hb := l.drift_nonneg
  let θ := min (1/2) (d/(2*(1+l.b)))
  have ht : 0 < θ := by unfold θ; positivity
  refine ⟨d,l,θ,hd,ht,min_le_left ..,?_⟩
  have h1 : d * (8*(C+1)) ≤ η*exp (-L) := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have h2 : θ * (2*(1+l.b)) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  linarith only [hd, h1, mul_le_mul_of_nonneg_right h2 hC, mul_nonneg ht.le hC,
    mul_nonneg hd.le hC]


theorem Probe.pow_exists (g : Probe) (ha : 1 ≤ a) :
    ∃ k : Probe, ∀ x, k.f x = g.f x ^ a := by
  let b := (1+‖g.f‖)^(a-1)
  have h : ∀ x, g.f x ^ a ≤ b*g.f x := by
    intro x
    rw [show g.f x ^ a = g.f x ^ (a-1) * g.f x by
      rw [← rpow_add_one' (g.pos x) (by linarith : a-1+1 ≠ 0),sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (g.pos x) ((le_abs_self _).trans
        ((g.f.norm_coe_le_norm x).trans (le_add_of_nonneg_left zero_le_one))) (sub_nonneg.mpr ha))
      (g.pos x)
  have hc : Continuous (fun x => g.f x ^ a) :=
    g.f.continuous.rpow_const fun _ => Or.inr (by linarith)
  refine ⟨⟨.ofNormedAddCommGroup _ hc (b*‖g.f‖) ?_,fun x => rpow_nonneg (g.pos x) _,?_⟩,
    fun _ => rfl⟩
  · intro x
    rw [Real.norm_of_nonneg (rpow_nonneg (g.pos x) _)]
    exact (h x).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (g.f.norm_coe_le_norm _)) (by unfold b; positivity))
  · exact (g.int.const_mul _).mono_nonneg hc.aestronglyMeasurable
      (ae_of_all _ fun x => rpow_nonneg (g.pos x) _) (ae_of_all _ h)

theorem uniform_rate_params (hC : 0 ≤ C) (hη : 0 < η)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2)
    (hL : 0 ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {P Q : Law} [IsFiniteMeasure P] [IsFiniteMeasure Q] {S : ℝ},
    Envelope P q C → Envelope Q q C → (∀ r, level P Q η r ≤ S) →
    ∀ (f : Probe), f.mass ≤ L → ∀ w ∈ Ioo (0:ℝ) 1, ∀ k : Probe,
      (∀ x, k.f x = (f.smooth w).f x ^ a) →
      2*w * (rate P (f.smooth w) k j - rate Q (f.smooth w) k j) ≤
        A * (S-level P Q η (f.smooth w)) := by
  obtain ⟨d,l,θ,hd,ht,ht',he⟩ := params hC hη L hj hq hq'
  have hb := l.drift_nonneg
  refine ⟨2*(l.ν.real univ * ((1+L)*L) + l.b*(1+L)/θ),by positivity,?_⟩
  intro P Q _ _ S hP hQ hs f hf w hw k hk
  have hw' := hw.1
  let c := θ*w/(1+L)
  have hc : 0 < c := by unfold c; positivity
  have hk' : ∀ x, k.f x ≤ ((1+L)/w)*(f.smooth w).f x := fun x =>
    (hk x).le.trans (f.height_power ha ha' hw' hw.2.le hf x)
  have hm : k.mass ≤ (1+L)/w * L :=
    (integral_mono k.int ((f.smooth w).int.const_mul _) hk').trans
      (by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((f.mass_smooth w).le.trans hf) (by positivity))
  have hh (x) : c * k.f x ≤ θ * (f.smooth w).f x := by
    refine (mul_le_mul_of_nonneg_left (hk' x) hc.le).trans_eq ?_
    unfold c
    field_simp
  have he' := he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg ((f.mass_smooth w).le.trans hf))) hη.le) zero_le_two)
  refine (mul_le_mul_of_nonneg_left (rate_cut (f.smooth w) k hP hQ hη.le hs hj hq.le hd.le l
    hc ht.le ht' hh he') (by positivity : 0 ≤ 2*w)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hs _))
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm
    (measureReal_nonneg)) le_rfl) (by positivity : 0 ≤ 2*w)).trans_eq ?_
  unfold c
  field_simp

theorem uniform_rate (hP : Envelope P q C) (hQ : Envelope Q q C)
    (hη : 0 < η) (hs : ∀ r, level P Q η r ≤ S)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2)
    (hL : 0 ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : Probe), f.mass ≤ L → ∀ w ∈ Ioo (0:ℝ) 1, ∀ k : Probe,
      (∀ x, k.f x = (f.smooth w).f x ^ a) →
      2*w * (rate P (f.smooth w) k j - rate Q (f.smooth w) k j) ≤
        A * (S-level P Q η (f.smooth w)) := by
  obtain ⟨A,hA,he⟩ := uniform_rate_params hP.nonneg hη ha ha' hj hq hq' hL
  exact ⟨A,hA,he hP hQ hs⟩

end Unified.Resolve
