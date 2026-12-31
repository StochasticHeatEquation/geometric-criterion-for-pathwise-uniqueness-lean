import CutoffEnvelope

/-! Average deterministic frozen-state increment equations on independent
sample spaces. The joint test and defect continuity follow by bounded
convergence, with path continuity needed only at each deterministic time. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Unified.Theory13.DC30

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Θ} [IsProbabilityMeasure Q]
    {X : ℝ → Ω → State} {V : ℝ → Θ → State}
    {D : Finset ℤ} {l α ε ξ γ v : ℝ} {e x f : State} {κ : Measure ℝ}

abbrev square (v : ℝ) := Icc 0 v ×ˢ Icc 0 v

def pair (X : ℝ → Ω → State) (V : ℝ → Θ → State)
    (H : State → State → ℝ) (p : ℝ × ℝ) (z : Ω × Θ) :=
  H (X p.1 z.1) (V p.2 z.2)

def mean (P : Measure Ω) (Q : Measure Θ) (X : ℝ → Ω → State)
    (V : ℝ → Θ → State) (H : State → State → ℝ) (p : ℝ × ℝ) :=
  ∫ z, pair X V H p z ∂P.prod Q

structure Law (P : Measure Ω) (D : Finset ℤ) (v : ℝ) (X : ℝ → Ω → State) : Prop where
  obs : ∀ t ∈ Icc 0 v, Measurable (X t)
  positive : ∀ t ∈ Icc 0 v, ∀ᵐ ω ∂P, ∀ i ∈ D, 0 ≤ X t ω i
  fixed : ∀ t ∈ Icc 0 v, ∀ᵐ ω ∂P,
    ContinuousWithinAt (fun r => X r ω) (Icc 0 v) t

theorem dominated_mean (hx : Law P D v X) (hv : Law Q D v V)
    {H : State → State → ℝ} (hc : Continuous (Function.uncurry H))
    {C : ℝ} (hb : ∀ u w : State, (∀ i ∈ D, 0 ≤ u i) → (∀ i ∈ D, 0 ≤ w i) →
      ‖H u w‖ ≤ C) :
    ContinuousOn (mean P Q X V H) (square v) ∧
    ∀ p ∈ square v, Integrable (pair X V H p) (P.prod Q) := by
  have hm (p : ℝ × ℝ) (hp : p ∈ square v) : Measurable (pair X V H p) :=
    hc.measurable.comp (((hx.obs _ hp.1).comp measurable_fst).prodMk
      ((hv.obs _ hp.2).comp measurable_snd))
  have hbound (p : ℝ × ℝ) (hp : p ∈ square v) :
      ∀ᵐ z ∂P.prod Q, ‖pair X V H p z‖ ≤ C := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q)).ae (hx.positive _ hp.1),
      (Measure.quasiMeasurePreserving_snd (μ := P)).ae (hv.positive _ hp.2)] with z hz hw
    exact hb _ _ hz hw
  refine ⟨?_,fun p hp => (integrable_const C).mono'
    (hm p hp).aestronglyMeasurable (hbound p hp)⟩
  intro p hp
  refine continuousWithinAt_of_dominated (F := pair X V H) (μ := P.prod Q)
    (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using (hm q hq).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq using hbound q hq
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q)).ae (hx.fixed _ hp.1),
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (hv.fixed _ hp.2)] with z hu hw
  have h₁ : ContinuousWithinAt (fun q : ℝ × ℝ => X q.1 z.1) (square v) p :=
    hu.comp (x := p) continuous_fst.continuousWithinAt (fun _ h => h.1)
  have h₂ : ContinuousWithinAt (fun q : ℝ × ℝ => V q.2 z.2) (square v) p :=
    hw.comp (x := p) continuous_snd.continuousWithinAt (fun _ h => h.2)
  exact hc.continuousAt.comp_continuousWithinAt (h₁.prodMk h₂)

theorem laplace_data (hl : 0 < l) (hx : Law P D v X) (hw : Law Q D v V) :
    ContinuousOn (mean P Q X V (laplace D l)) (square v) ∧
    ∀ p ∈ square v, Integrable (pair X V (laplace D l) p) (P.prod Q) := by
  refine dominated_mean hx hw (C := 1) ?_ ?_
  · unfold Function.uncurry laplace
    fun_prop
  · intro u w hu hw'
    rw [Real.norm_of_nonneg (show 0 ≤ laplace D l u w from (Real.exp_pos _).le)]
    exact laplace_le_one hl hu hw'

set_option maxHeartbeats 620000 in
theorem defect_continuous (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hr : Represents κ ξ γ α)
    (hx : Law P D v X) (hw : Law Q D v V) :
    ContinuousOn (mean P Q X V (defect D l α e (exponent ξ γ α) (truncated κ ε)))
      (square v) := by
  let B : ℝ → ℝ := fun r => truncated κ ε (max 0 r)
  have hB : Continuous B := (continuous_cut hε hr).comp_continuous
    (f := fun r => max 0 r) (by fun_prop) (fun x => show 0 ≤ max 0 x from le_max_left _ _)
  let A := exponent ξ γ α
  have hA : Continuous A :=
    (Real.continuous_rpow_const ha).comp
      (((Real.continuous_rpow_const hg).comp (continuous_id.add (continuous_const (y := ξ)))).sub
        (continuous_const (y := ξ^γ)))
  have eq (u w : State) (hu : ∀ i ∈ D, 0 ≤ u i) :
      defect D l α e A B u w = defect D l α e A (truncated κ ε) u w := by
    unfold defect
    refine congrArg (fun z : ℝ => l * laplace D l u w * z) ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [B, max_eq_right (hu i hi)]
  have hc : Continuous (Function.uncurry (defect D l α e A B)) := by
    have ht : Continuous (Function.uncurry (laplace D l)) := by
      unfold Function.uncurry laplace
      fun_prop
    change Continuous (fun p : State × State => l * laplace D l p.1 p.2 *
      ∑ i ∈ D, e i * (p.2 i)^α * (A (p.1 i) - B (p.1 i)))
    refine ((continuous_const (y := l)).mul ht).mul (continuous_finsetSum D fun i _ => ?_)
    exact (continuous_const.mul ((Real.continuous_rpow_const ha).comp
      ((continuous_apply i).comp continuous_snd))).mul
      ((hA.comp ((continuous_apply i).comp continuous_fst)).sub
        (hB.comp ((continuous_apply i).comp continuous_fst)))
  have hbound (u w : State) (hu : ∀ i ∈ D, 0 ≤ u i) (hv : ∀ i ∈ D, 0 ≤ w i) :
      ‖defect D l α e A B u w‖ ≤ budget D l ξ γ α := by
    obtain ⟨h0,h1⟩ := defect_bound (ε := ε) hl ha ha' hξ hg hg' he hr hu hv
    rw [eq u w hu, Real.norm_of_nonneg h0]
    exact h1
  refine (dominated_mean hx hw hc hbound).1.congr ?_
  intro p hp
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q)).ae
    (hx.positive _ hp.1)] with z hz
  exact (eq _ _ hz).symm

/-- The two independent one-law equations are averaged only after freezing
the opposite state. Fubini is used with a certified integrable section. -/
theorem average_increment {a b : ℝ} {g : ℝ → Θ → ℝ} {u w : Θ → ℝ}
    (hg : Integrable (Function.uncurry g) ((slab a b).prod Q))
    (hu : Integrable u Q) (hw : Integrable w Q)
    (h : ∀ᵐ z ∂Q, (∫ t in Ioc a b, g t z) = u z - w z) :
    (∫ t in Ioc a b, ∫ z, g t z ∂Q) = (∫ z, u z ∂Q) - ∫ z, w z ∂Q := by
  rw [integral_integral_swap hg, ← integral_sub hu hw]
  exact integral_congr_ae h

structure Frozen (P : Measure Ω) (Q : Measure Θ) (X : ℝ → Ω → State) (V : ℝ → Θ → State)
    (D : Finset ℤ) (l α v : ℝ) (e : State) (A B : ℝ → ℝ) : Prop where
  forward : ∀ w : State, (∀ i ∈ D, 0 ≤ w i) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ v →
      (∫ t in Ioc a b, ∫ ω, action D l α e A (X t ω) w ∂P) =
        (∫ ω, laplace D l (X b ω) w ∂P) - ∫ ω, laplace D l (X a ω) w ∂P
  dual : ∀ u : State, (∀ i ∈ D, 0 ≤ u i) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ v →
      (∫ t in Ioc a b, ∫ η, action D l α e B u (V t η) ∂Q) =
        (∫ η, laplace D l u (V b η) ∂Q) - ∫ η, laplace D l u (V a η) ∂Q
  forwardInt : ∀ s ∈ Icc 0 v, Integrable
    (fun z : ℝ × Θ => ∫ ω, action D l α e A (X z.1 ω) (V s z.2) ∂P) ((slab 0 v).prod Q)
  dualInt : ∀ s ∈ Icc 0 v, Integrable
    (fun z : ℝ × Ω => ∫ η, action D l α e B (X s z.2) (V z.1 η) ∂Q) ((slab 0 v).prod P)
  law : ∀ C, C = A ∨ C = B → ∀ p ∈ square v,
    Integrable (pair X V (action D l α e C) p) (P.prod Q)
  time : ∀ C, C = A ∨ C = B →
    Integrable (mean P Q X V (action D l α e C)) ((slab 0 v).prod (slab 0 v))

theorem slab_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ v) : slab a b ≤ slab 0 v :=
  Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb)

theorem forward_mix {A B : ℝ → ℝ} (hl : 0 < l) (hx : Law P D v X) (hw : Law Q D v V)
    (h : Frozen P Q X V D l α v e A B) :
    Increments v (mean P Q X V (laplace D l) ∘ Prod.swap)
      (mean P Q X V (action D l α e A) ∘ Prod.swap) := by
  intro s hs a b ha hab hb
  have h₁ := (laplace_data hl hx hw).2 (a,s) ⟨⟨ha, hab.trans hb⟩, hs⟩
  have h₂ := (laplace_data hl hx hw).2 (b,s) ⟨⟨ha.trans hab,hb⟩,hs⟩
  let g : ℝ → Θ → ℝ := fun t η => ∫ ω, action D l α e A (X t ω) (V s η) ∂P
  have hi : Integrable (Function.uncurry g) ((slab a b).prod Q) :=
    (h.forwardInt s hs).mono_measure (Measure.prod_mono (slab_mono ha hb) le_rfl)
  change (∫ t in Ioc a b, mean P Q X V (action D l α e A) (t,s)) =
    mean P Q X V (laplace D l) (b,s) - mean P Q X V (laplace D l) (a,s)
  unfold mean
  rw [integral_prod_symm _ h₂, integral_prod_symm _ h₁]
  refine Eq.trans ?_ (average_increment hi h₂.integral_prod_right h₁.integral_prod_right ?_)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact integral_prod_symm _ (h.law A (.inl rfl) (t,s)
      ⟨⟨ha.trans ht.1.le, ht.2.trans hb⟩,hs⟩)
  · filter_upwards [hw.positive s hs] with η hη
    exact h.forward _ hη a b ha hab hb

theorem dual_mix {A B : ℝ → ℝ} (hl : 0 < l) (hx : Law P D v X) (hw : Law Q D v V)
    (h : Frozen P Q X V D l α v e A B) :
    Increments v (mean P Q X V (laplace D l)) (mean P Q X V (action D l α e B)) := by
  intro s hs a b ha hab hb
  have h₁ := (laplace_data hl hx hw).2 (s,a) ⟨hs,ha,hab.trans hb⟩
  have h₂ := (laplace_data hl hx hw).2 (s,b) ⟨hs,ha.trans hab,hb⟩
  let g : ℝ → Ω → ℝ := fun t ω => ∫ η, action D l α e B (X s ω) (V t η) ∂Q
  have hi : Integrable (Function.uncurry g) ((slab a b).prod P) :=
    (h.dualInt s hs).mono_measure (Measure.prod_mono (slab_mono ha hb) le_rfl)
  unfold mean
  rw [integral_prod _ h₂, integral_prod _ h₁]
  refine Eq.trans ?_ (average_increment hi h₂.integral_prod_left h₁.integral_prod_left ?_)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact integral_prod _ (h.law B (.inr rfl) (s,t)
      ⟨hs,ha.trans ht.1.le, ht.2.trans hb⟩)
  · filter_upwards [hx.positive s hs] with ω hω
    exact h.dual _ hω a b ha hab hb

theorem cutoff_product (hl : 0 < l) (hv : 0 < v) (ha : 1 < α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 1/α ≤ γ) (hg' : γ < 1) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hr : Represents κ ξ γ α)
    (hx : Law P D v X) (hw : Law Q D v V)
    (hx0 : ∀ᵐ ω ∂P, X 0 ω = x) (hw0 : ∀ᵐ η ∂Q, V 0 η = f)
    (h : Frozen P Q X V D l α v e (exponent ξ γ α) (truncated κ ε)) :
    (∫ ω, laplace D l (X v ω) f ∂P) - (∫ η, laplace D l x (V v η) ∂Q) =
      (∫ t in (0 : ℝ)..v, ∫ z, defect D l α e (exponent ξ γ α) (truncated κ ε)
        (X t z.1) (V (v-t) z.2) ∂P.prod Q) ∧
    (∫ η, laplace D l x (V v η) ∂Q) ≤ ∫ ω, laplace D l (X v ω) f ∂P := by
  have ha₀ := (zero_lt_one.trans ha).le
  have hg₀ := (div_nonneg zero_le_one ha₀).trans hg
  let XX : ℝ → Ω × Θ → State := fun t z => X t z.1
  let VV : ℝ → Ω × Θ → State := fun t z => V t z.2
  have hd : TimeData (P.prod Q) XX VV v D l α e (exponent ξ γ α) (truncated κ ε) :=
    ⟨(laplace_data hl hx hw).1,defect_continuous hl ha₀ ha' hξ hg₀ hg'.le hε he hr hx hw,
      forward_mix hl hx hw h,dual_mix hl hx hw h,h.time,h.law⟩
  have h₀ : ∀ᵐ z ∂P.prod Q, XX 0 z = x :=
    (Measure.quasiMeasurePreserving_fst (ν := Q)).ae hx0
  have h₁ : ∀ᵐ z ∂P.prod Q, VV 0 z = f :=
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae hw0
  have hcomp := cutoff_comparison hl hv he (first_cut hε hr) hr
    (fun t ht => (Measure.quasiMeasurePreserving_fst (ν := Q)).ae (hx.positive t ht))
    (fun t ht => (Measure.quasiMeasurePreserving_snd (μ := P)).ae (hw.positive t ht))
    h₀ h₁ hd
  have hfwd : (∫ z, laplace D l (XX v z) f ∂P.prod Q) = ∫ ω, laplace D l (X v ω) f ∂P := by
    simpa [XX, Measure.real] using
      (integral_fun_fst (μ := P) (ν := Q) (fun ω => laplace D l (X v ω) f))
  have hdual : (∫ z, laplace D l x (VV v z) ∂P.prod Q) = ∫ η, laplace D l x (V v η) ∂Q := by
    simpa [VV, Measure.real] using
      (integral_fun_snd (μ := P) (ν := Q) (fun η => laplace D l x (V v η)))
  rw [hfwd,hdual] at hcomp
  exact hcomp

end Unified.Theory13.DC30
end

#check Unified.Theory13.DC30.dominated_mean
#print axioms Unified.Theory13.DC30.dominated_mean
#check Unified.Theory13.DC30.laplace_data
#print axioms Unified.Theory13.DC30.laplace_data
#check Unified.Theory13.DC30.defect_continuous
#print axioms Unified.Theory13.DC30.defect_continuous
#check Unified.Theory13.DC30.average_increment
#print axioms Unified.Theory13.DC30.average_increment
#check Unified.Theory13.DC30.forward_mix
#print axioms Unified.Theory13.DC30.forward_mix
#check Unified.Theory13.DC30.dual_mix
#print axioms Unified.Theory13.DC30.dual_mix
#check Unified.Theory13.DC30.cutoff_product
#print axioms Unified.Theory13.DC30.cutoff_product
