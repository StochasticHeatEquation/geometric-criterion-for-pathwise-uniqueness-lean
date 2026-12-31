import CutoffDynkin

/-! Separate one-system first moment conditions for all product integrals.
No mixed-law integrability hypothesis and no moment of order α of X. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Unified.Theory13.DC30

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Θ} [IsProbabilityMeasure Q]
    {X : ℝ → Ω → State} {V : ℝ → Θ → State}
    {D : Finset ℤ} {l α ε ξ γ v : ℝ} {e x w f : State} {κ : Measure ℝ}

def forwardSize (D : Finset ℤ) (l ξ γ α : ℝ) (x : State) :=
  l * (∑ i ∈ D, ‖heat D l x i‖) + budget D l ξ γ α

def dualSize (D : Finset ℤ) (w : State) := 1 + ∑ i ∈ D, ‖w i‖

def Choice (κ : Measure ℝ) (ε ξ γ α : ℝ) (C : ℝ → ℝ) :=
  C = exponent ξ γ α ∨ C = truncated κ ε

theorem cut_measurable (hε : 0 < ε) (hr : Represents κ ξ γ α) :
    Measurable (truncated κ ε) := by
  have hc : Integrable (fun _ => ε) (κ.restrict (Ici ε)) := by
    refine (first_cut hε hr).mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    rwa [Real.norm_of_nonneg hε.le]
  letI : IsFiniteMeasure (κ.restrict (Ici ε)) :=
    (integrable_const_iff_isFiniteMeasure hε.ne').mp hc
  have hm : Continuous (fun p : ℝ × ℝ => remainder p.1 p.2) := by
    unfold remainder
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := κ.restrict (Ici ε))).measurable

theorem action_measurable (D : Finset ℤ) (l : ℝ) (e : State)
    (hε : 0 < ε) (hr : Represents κ ξ γ α) (hg : 0 ≤ γ) (ha : 0 ≤ α)
    {C : ℝ → ℝ} (h : Choice κ ε ξ γ α C) :
    Measurable (Function.uncurry (action D l α e C)) := by
  have hC : Measurable C := by
    rcases h with rfl|rfl
    · exact ((Real.continuous_rpow_const ha).comp
        (((Real.continuous_rpow_const hg).comp (continuous_id.add
          (continuous_const (y := ξ)))).sub (continuous_const (y := ξ^γ)))).measurable
    · exact cut_measurable hε hr
  have hh (i : ℤ) : Continuous (fun p : State × State => heat D l p.1 i) := by
    unfold heat ext0
    split_ifs <;> fun_prop
  have hlp : Continuous (Function.uncurry (laplace D l)) := by
    unfold Function.uncurry laplace
    fun_prop
  change Measurable (fun p : State × State =>
    -(l * laplace D l p.1 p.2) * (∑ i ∈ D, p.2 i * heat D l p.1 i) +
    l * laplace D l p.1 p.2 * ∑ i ∈ D, e i * (p.2 i)^α * C (p.1 i))
  have hm : Measurable (fun p : State × State => l * laplace D l p.1 p.2) :=
    measurable_const.mul hlp.measurable
  refine (hm.neg.mul ?_).add (hm.mul ?_)
  · exact (continuous_finsetSum D fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul (hh i)).measurable
  · exact Finset.measurable_fun_sum D fun i _ =>
      (measurable_const.mul (((Real.continuous_rpow_const ha).comp
        ((continuous_apply i).comp continuous_snd)).measurable)).mul
        (hC.comp ((measurable_pi_apply i).comp measurable_fst))

theorem action_bound (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hr : Represents κ ξ γ α)
    {C : ℝ → ℝ} (h : Choice κ ε ξ γ α C)
    (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    ‖action D l α e C x w‖ ≤ forwardSize D l ξ γ α x * dualSize D w := by
  have hC (i : ℤ) (hi : i ∈ D) : 0 ≤ C (x i) ∧ C (x i) ≤ exponent ξ γ α (x i) := by
    have ht := trunc_le (ε := ε) hr (hx i hi)
    rcases h with rfl|rfl
    · exact ⟨ht.1.trans ht.2, le_rfl⟩
    · exact ht
  have hp : 0 ≤ laplace D l x w := (Real.exp_pos _).le
  have hw1 : 1 ≤ dualSize D w := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcost : 0 ≤ budget D l ξ γ α := by unfold budget lip; positivity
  have hlin : ‖∑ i ∈ D, w i * heat D l x i‖ ≤
      (∑ i ∈ D, ‖heat D l x i‖) * dualSize D w := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)
  have hp' (i : ℤ) (hi : i ∈ D) : 0 ≤ e i := by
    rcases he i hi with ht|ht <;> simp [ht]
  unfold action forwardSize
  rw [add_mul, mul_assoc l (∑ i ∈ D, ‖heat D l x i‖) (dualSize D w)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg hl.le hp)]
    exact mul_le_mul (mul_le_of_le_one_right hl.le (laplace_le_one hl hx hw)) hlin
      (norm_nonneg _) hl.le
  · refine le_trans (b := budget D l ξ γ α) ?_ (le_mul_of_one_le_right hcost hw1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hl.le hp)
      (Finset.sum_nonneg fun i hi => mul_nonneg
        (mul_nonneg (hp' i hi) (Real.rpow_nonneg (hw i hi) _)) (hC i hi).1))]
    unfold budget
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases he i hi with hei|hei
    · rw [hei,zero_mul,zero_mul,mul_zero]
      unfold lip
      positivity
    rw [hei,one_mul,mul_assoc l]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (damp_site hl ha ha' hξ hg hg' hx hw hi)) hl.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC i hi).2
      (Real.rpow_nonneg (hw i hi) _)) hp

structure Moment (P : Measure Ω) (v : ℝ) (X : ℝ → Ω → State) (f : State → ℝ) : Prop where
  joint : Measurable (Function.uncurry X)
  fixed : ∀ s ∈ Icc 0 v, Integrable (fun ω => f (X s ω)) P
  total : Integrable (fun t => ∫ ω, f (X t ω) ∂P) (slab 0 v)

structure Four (P : Measure Ω) (Q : Measure Θ) (v : ℝ)
    (X : ℝ → Ω → State) (V : ℝ → Θ → State) (H : State → State → ℝ) : Prop where
  forward : ∀ s ∈ Icc 0 v, Integrable
    (fun z : ℝ × Θ => ∫ ω, H (X z.1 ω) (V s z.2) ∂P) ((slab 0 v).prod Q)
  dual : ∀ s ∈ Icc 0 v, Integrable
    (fun z : ℝ × Ω => ∫ η, H (X s z.2) (V z.1 η) ∂Q) ((slab 0 v).prod P)
  law : ∀ p ∈ square v, Integrable (pair X V H p) (P.prod Q)
  time : Integrable (mean P Q X V H) ((slab 0 v).prod (slab 0 v))

theorem four_of_moments (hx : Law P D v X) (hw : Law Q D v V)
    {f g : State → ℝ} (mx : Moment P v X f) (mw : Moment Q v V g)
    {H : State → State → ℝ} (hm : Measurable (Function.uncurry H))
    (hb : ∀ x w : State, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ w i) →
      ‖H x w‖ ≤ f x * g w) :
    Four P Q v X V H := by
  have ht : ∀ᵐ t ∂slab 0 v, t ∈ Icc 0 v :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le,h.2⟩
  have hbd (p : ℝ × ℝ) (hp : p ∈ square v) : ∀ᵐ z ∂P.prod Q,
      ‖pair X V H p z‖ ≤ f (X p.1 z.1) * g (V p.2 z.2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q)).ae (hx.positive _ hp.1),
      (Measure.quasiMeasurePreserving_snd (μ := P)).ae (hw.positive _ hp.2)] with z hz hy
    exact hb _ _ hz hy
  constructor
  · intro s hs
    have hm' : Measurable (fun z : (ℝ × Θ) × Ω =>
        H (X z.1.1 z.2) (V s z.1.2)) :=
      hm.comp ((mx.joint.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
        ((hw.obs s hs).comp measurable_fst.snd))
    refine (mx.total.mul_prod (mw.fixed s hs)).mono'
      (hm'.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q)).ae ht,
      (Measure.quasiMeasurePreserving_snd (μ := slab 0 v)).ae (hw.positive _ hs)] with z hz hy
    have h := norm_integral_le_of_norm_le ((mx.fixed _ hz).mul_const (g (V s z.2)))
      (f := fun ω => H (X z.1 ω) (V s z.2))
      ((hx.positive _ hz).mono fun ω hω => hb _ _ hω hy)
    rwa [integral_mul_const] at h
  · intro s hs
    have hm' : Measurable (fun z : (ℝ × Ω) × Θ =>
        H (X s z.1.2) (V z.1.1 z.2)) :=
      hm.comp (((hx.obs s hs).comp measurable_fst.snd).prodMk
        (mw.joint.comp (measurable_fst.fst.prodMk measurable_snd)))
    refine (mw.total.mul_prod (mx.fixed s hs)).mono'
      (hm'.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae ht,
      (Measure.quasiMeasurePreserving_snd (μ := slab 0 v)).ae (hx.positive _ hs)] with z hz hy
    have h := norm_integral_le_of_norm_le ((mw.fixed _ hz).const_mul (f (X s z.2)))
      (f := fun η => H (X s z.2) (V z.1 η))
      ((hw.positive _ hz).mono fun η hη => hb _ _ hy hη)
    rwa [integral_const_mul, mul_comm (f _)] at h
  · intro p hp
    have hm' : Measurable (pair X V H p) :=
      hm.comp (((hx.obs _ hp.1).comp measurable_fst).prodMk ((hw.obs _ hp.2).comp measurable_snd))
    exact ((mx.fixed _ hp.1).mul_prod (mw.fixed _ hp.2)).mono'
      hm'.aestronglyMeasurable (hbd p hp)
  · have hm' : Measurable (fun z : (ℝ × ℝ) × Ω × Θ => pair X V H z.1 z.2) :=
      hm.comp ((mx.joint.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
        (mw.joint.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
    refine (mx.total.mul_prod mw.total).mono'
      (hm'.stronglyMeasurable.integral_prod_right' (ν := P.prod Q)).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := slab 0 v)).ae ht,
      (Measure.quasiMeasurePreserving_snd (μ := slab 0 v)).ae ht] with p hp hq
    have h := norm_integral_le_of_norm_le ((mx.fixed _ hp).mul_prod (mw.fixed _ hq))
      (hbd p ⟨hp,hq⟩)
    exact h.trans_eq (integral_prod_mul (μ := P) (ν := Q) (fun ω => f (X p.1 ω)) (fun η => g (V p.2 η)))

theorem all_integrals (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hr : Represents κ ξ γ α)
    (hx : Law P D v X) (hw : Law Q D v V)
    (mx : Moment P v X (forwardSize D l ξ γ α)) (mw : Moment Q v V (dualSize D))
    {C : ℝ → ℝ} (h : Choice κ ε ξ γ α C) :
    Four P Q v X V (action D l α e C) :=
  four_of_moments hx hw mx mw (action_measurable D l e hε hr hg ha h)
    (fun _ _ => action_bound hl ha ha' hξ hg hg' he hr h)

theorem comparison_first_moment (hl : 0 < l) (hv : 0 < v) (ha : 1 < α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 1/α ≤ γ) (hg' : γ < 1) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hr : Represents κ ξ γ α)
    (hx : Law P D v X) (hw : Law Q D v V)
    (hx0 : ∀ᵐ ω ∂P, X 0 ω = x) (hw0 : ∀ᵐ η ∂Q, V 0 η = f)
    (mx : Moment P v X (forwardSize D l ξ γ α)) (mw : Moment Q v V (dualSize D))
    (forward : ∀ w : State, (∀ i ∈ D, 0 ≤ w i) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ v →
      (∫ t in Ioc a b, ∫ ω, action D l α e (exponent ξ γ α) (X t ω) w ∂P) =
        (∫ ω, laplace D l (X b ω) w ∂P) - ∫ ω, laplace D l (X a ω) w ∂P)
    (dual : ∀ u : State, (∀ i ∈ D, 0 ≤ u i) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ v →
      (∫ t in Ioc a b, ∫ η, action D l α e (truncated κ ε) u (V t η) ∂Q) =
        (∫ η, laplace D l u (V b η) ∂Q) - ∫ η, laplace D l u (V a η) ∂Q) :
    (∫ ω, laplace D l (X v ω) f ∂P) - (∫ η, laplace D l x (V v η) ∂Q) =
      (∫ t in (0 : ℝ)..v, ∫ z, defect D l α e (exponent ξ γ α) (truncated κ ε)
        (X t z.1) (V (v-t) z.2) ∂P.prod Q) ∧
    (∫ η, laplace D l x (V v η) ∂Q) ≤ ∫ ω, laplace D l (X v ω) f ∂P := by
  have ha₀ := (zero_lt_one.trans ha).le
  have hg₀ := (div_nonneg zero_le_one ha₀).trans hg
  have h₄ := fun {C : ℝ → ℝ} (h : Choice κ ε ξ γ α C) =>
    all_integrals hl ha₀ ha' hξ hg₀ hg'.le hε he hr hx hw mx mw h
  exact cutoff_product hl hv ha ha' hξ hg hg' hε he hr hx hw hx0 hw0
    ⟨forward, dual, (h₄ (C := exponent ξ γ α) (Or.inl rfl)).forward,
      (h₄ (C := truncated κ ε) (Or.inr rfl)).dual,
      fun _ h => (h₄ h).law, fun _ h => (h₄ h).time⟩

end Unified.Theory13.DC30
end

#check Unified.Theory13.DC30.cut_measurable
#print axioms Unified.Theory13.DC30.cut_measurable
#check Unified.Theory13.DC30.action_measurable
#print axioms Unified.Theory13.DC30.action_measurable
#check Unified.Theory13.DC30.action_bound
#print axioms Unified.Theory13.DC30.action_bound
#check Unified.Theory13.DC30.four_of_moments
#print axioms Unified.Theory13.DC30.four_of_moments
#check Unified.Theory13.DC30.all_integrals
#print axioms Unified.Theory13.DC30.all_integrals
#check Unified.Theory13.DC30.comparison_first_moment
#print axioms Unified.Theory13.DC30.comparison_first_moment
