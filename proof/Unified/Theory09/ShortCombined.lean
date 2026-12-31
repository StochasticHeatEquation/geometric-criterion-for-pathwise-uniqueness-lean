import Unified.Local17.CommonUpper

/-! Uniform short-ratio estimate for the killed kernel and its zero extension.
The ordered realizations may depend on the ratio and the ordered pair. -/
open MeasureTheory ProbabilityTheory Set SheTheorem
open Unified.Local17 Unified.Local17.Physical
open scoped ENNReal NNReal

noncomputable section
namespace Unified.Theory09

universe u

def ShortOrder (K : Law) (k b : ℝ) : Prop :=
  ∀ s ∈ Icc b 1, ∀ μ ν : FM, (ν : Measure ℝ) ≤ (μ : Measure ℝ) → μ ≠ ν →
    ∃ (Ω : Type u) (_m : MeasurableSpace Ω) (p : Measure Ω) (U W : Ω → FM),
      IsProbabilityMeasure p ∧ Measurable U ∧ Measurable W ∧
      p.map U = full K k s μ ∧ p.map W = full K k s ν ∧
      ∀ᵐ ω ∂p, (W ω : Measure ℝ) ≤ (U ω : Measure ℝ)

variable {K : Law} {k b C s N S : ℝ} {f : State → ℝ}

theorem short_weight_mean (hc : 0 ≤ C) (sq : shortSquares K k b C)
    (hs : s ∈ Icc b 1) (μ : FM) (law : heatRead K s μ) :
    Integrable (restoreZero 0 V) (full K k s μ) ∧
    (∫ ν, restoreZero 0 V ν ∂full K k s μ) ≤ Real.sqrt C * restoreZero 0 V μ := by
  let W := restoreZero 0 V
  let Q := full K k s μ
  let _ : IsProbabilityMeasure Q := ⟨full_mass k μ law⟩
  have mw : Measurable W := restore_meas (measurable_weight my mz (1/4) 8)
  have nn (x : FM) : 0 ≤ W x := by
    by_cases h : x = 0
    · simp [W,h]
    let y : State := ⟨x,h⟩
    change 0 ≤ restoreZero 0 V y.val
    rw [restoreZero_val]
    exact (weight_pos yp zn (1/4) 8 y).le
  have sn : 0 ≤ᵐ[Q] (fun ν => W ν ^ 2) := ae_of_all _ fun ν => sq_nonneg _
  have i : Integrable (fun ν => W ν ^ 2) Q :=
    (lintegral_ofReal_ne_top_iff_integrable (mw.pow_const (2:ℕ)).aestronglyMeasurable sn).mp
      ((sq s hs μ).trans_lt ENNReal.ofReal_lt_top).ne
  have j : Integrable W Q := by
    refine (i.add (integrable_const (1:ℝ))).mono' mw.aestronglyMeasurable (ae_of_all _ ?_)
    intro x
    change ‖W x‖ ≤ W x ^ 2 + 1
    rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]
    nlinarith [sq_nonneg (W x - 1)]
  have a := sq s hs μ
  rw [← ofReal_integral_eq_lintegral_ofReal i sn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sq_nonneg _))] at a
  let m := ∫ ν, W ν ∂Q
  have cmp : (∫ ν, 2*m * W ν - m^2 ∂Q) ≤ ∫ ν, W ν ^ 2 ∂Q := by
    apply integral_mono ((j.const_mul (2*m)).sub (integrable_const _)) i
    intro ν
    change 2*m*W ν-m^2 ≤ W ν^2
    nlinarith [sq_nonneg (W ν-m)]
  rw [integral_sub (j.const_mul (2*m)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at cmp
  have v : m^2 ≤ C * W μ^2 := calc
    _ = 2*m*m-m^2 := by ring
    _ ≤ _ := cmp.trans a
  have h := Real.sqrt_le_sqrt v
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hc, Real.sqrt_sq (nn μ)] at h
  exact ⟨j,(le_abs_self m).trans h⟩

theorem short_signed (hc : 0 ≤ C) (sq : shortSquares K k b C)
    (hs : s ∈ Icc b 1) (law : ∀ μ, heatRead K s μ)
    (mf : Measurable f) (hn : 0 ≤ N) (dom : ∀ x, |f x| ≤ N * V x) (μ : FM) :
    Integrable (restoreZero 0 f) (full K k s μ) ∧
    |act (full K k s) (restoreZero 0 f) μ| ≤ N * Real.sqrt C * restoreZero 0 V μ := by
  obtain ⟨i,m⟩ := short_weight_mean hc sq hs μ (law μ)
  have cmp (x : FM) : |restoreZero 0 f x| ≤ N * restoreZero 0 V x := by
    rw [restore_V]
    exact restore_size dom x
  have j : Integrable (restoreZero 0 f) (full K k s μ) :=
    (i.const_mul N).mono' (restore_meas mf).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact cmp x)
  refine ⟨j,abs_integral_le_integral_abs.trans ((integral_mono j.abs (i.const_mul N) cmp).trans ?_)⟩
  rw [integral_const_mul,mul_assoc N]
  exact mul_le_mul_of_nonneg_left m hn

theorem short_restrict (sp : 0 < s) (law : ∀ μ, heatRead K s μ)
    (mf : Measurable f) (x : State)
    (i : Integrable (restoreZero 0 f) (full K k s x.val))
    (a : |act (full K k s) (restoreZero 0 f) x.val| ≤ N * restoreZero 0 V x.val) :
    Integrable f (transition K k s x) ∧ |act (transition K k s) f x| ≤ N * V x := by
  rw [full_restored sp (law 0) mf k,restoreZero_val,restoreZero_val] at a
  rw [full,Kernel.map_apply _ (focus_meas _ _ _)] at i
  have j : Integrable (restoreZero 0 f) ((transition K k s x).map Subtype.val) := by
    rw [killed K k s x]
    exact i.restrict
  have h := (integrable_map_measure (restore_meas mf).aestronglyMeasurable
    measurable_subtypeVal.aemeasurable).mp j
  refine ⟨?_,a⟩
  simpa only [Function.comp_def,restoreZero_val] using h

theorem short_pair_means {μ ν : FM} {Ω : Type u} [MeasurableSpace Ω]
    {p : Measure Ω} [IsProbabilityMeasure p] {U W : Ω → FM}
    (hb : 0 < b) (hk : 0 ≤ k) (hs : s ∈ Icc b 1)
    (law : ∀ x, heatRead K s x) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (mu : Measurable U) (mw : Measurable W)
    (u : p.map U = full K k s μ) (w : p.map W = full K k s ν)
    (ord : ∀ᵐ ω ∂p, (W ω : Measure ℝ) ≤ (U ω : Measure ℝ)) :
    let D := b ^ (-k) * Real.sqrt 128
    let d := fun ω => gap (U ω) (W ω)
    let H := fun ω => loadPair (U ω) (W ω)
    Integrable d p ∧ (∫ ω, d ω ∂p) ≤ D * gap μ ν ∧
    Integrable H p ∧ (∫ ω, H ω ∂p) ≤ (1+D) * loadPair μ ν := by
  have t : s ∈ Ioc (0:ℝ) 1 := ⟨hb.trans_le hs.1,hs.2⟩
  obtain ⟨i,_,e⟩ := distance_mean t (law μ) (law ν) mu mw u w pair ord
  obtain ⟨j,a⟩ := height_mean t (law μ) (law ν) mu mw u w
  have l := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hb hs.1 (neg_nonpos.mpr hk)) (Real.sqrt_nonneg 128)
  exact ⟨i,e.trans (mul_le_mul_of_nonneg_right l (tail_nonneg _ _)),
    j,a.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl l)
      (zero_le_one.trans (load_one μ ν)))⟩

theorem short_ordered (hb : 0 < b) (hk : 0 ≤ k) (hs : s ∈ Icc b 1)
    (law : ∀ μ, heatRead K s μ) (couple : ShortOrder.{u} K k b)
    (mf : Measurable f) (hS : 0 ≤ S) (osc : Osc (modulus Y cost (1/8)) f S)
    (i : ∀ x, Integrable (restoreZero 0 f) (full K k s x))
    (μ ν : FM) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) (ne : μ ≠ ν) :
    let D := b ^ (-k) * Real.sqrt 128
    let g := act (full K k s) (restoreZero 0 f)
    |g μ - g ν| ≤ S * (1+D+1+D) * charge μ ν := by
  obtain ⟨Ω,m,p,U,W,prob,mu,mw,u,w,ord⟩ := couple s hs μ ν pair ne
  obtain ⟨id',ed,ih,eh⟩ := short_pair_means hb hk hs law pair mu mw u w ord
  have ma := restore_meas mf
  have ix := i μ
  have iy := i ν
  rw [← u,integrable_map_measure ma.aestronglyMeasurable mu.aemeasurable] at ix
  rw [← w,integrable_map_measure ma.aestronglyMeasurable mw.aemeasurable] at iy
  let A := fun ω => |restoreZero 0 f (U ω) - restoreZero 0 f (W ω)|
  have av : |act (full K k s) (restoreZero 0 f) μ - act (full K k s) (restoreZero 0 f) ν| ≤
      ∫ ω, A ω ∂p := by
    rw [act,act,← u,← w,integral_map mu.aemeasurable ma.aestronglyMeasurable,
      integral_map mw.aemeasurable ma.aestronglyMeasurable]
    change |(∫ ω, (restoreZero 0 f ∘ U) ω ∂p) - ∫ ω, (restoreZero 0 f ∘ W) ω ∂p| ≤ _
    rw [← integral_sub ix iy]
    exact abs_integral_le_integral_abs
  refine av.trans (mean_eighth (X := fun ω => loadPair (U ω) (W ω))
    (Y := fun ω => gap (U ω) (W ω)) (A := A)
    (zero_lt_one.trans_le (load_one μ ν)) (gap_pos ne) hS ih id' (ix.sub iy).abs
    (ae_of_all _ fun ω => zero_le_one.trans (load_one _ _))
    (ae_of_all _ fun ω => tail_nonneg _ _) eh ed (ae_of_all _ ?_))
  intro ω
  exact (restore_osc osc (U ω) (W ω)).trans_eq (mul_assoc _ _ _)

theorem short_osc (hb : 0 < b) (hk : 0 ≤ k) (hs : s ∈ Icc b 1)
    (law : ∀ μ, heatRead K s μ) (couple : ShortOrder.{u} K k b)
    (mf : Measurable f) (hS : 0 ≤ S) (osc : Osc (modulus Y cost (1/8)) f S)
    (i : ∀ x, Integrable (restoreZero 0 f) (full K k s x)) :
    let D := b ^ (-k) * Real.sqrt 128
    Osc (modulus Y cost (1/8)) (act (transition K k s) f) (4*(S*(1+D+1+D))) := by
  intro D x y
  let g := act (full K k s) (restoreZero 0 f)
  have u := unordered (g := g) (show 0 ≤ S * (1+D+1+D) by unfold D; positivity)
    (short_ordered hb hk hs law couple mf hS osc i) (state x) (state y)
  have eq (z : Option State) : g (state z) = extZero (act (transition K k s) f) z := by
    unfold g
    rw [full_restored (hb.trans_le hs.1) (law 0) mf k]
    cases z <;> simp only [state,extZero,restoreZero_zero,restoreZero_val]
  have hY (z : Option State) : moment (state z) 128 = extZero Y z := by
    cases z <;> simp only [state,extZero,Y,Unified.Local17.Physical.moment_zero]
  rw [eq,eq,charge,loadPair,hY,hY] at u
  exact u

theorem short_combined_bound (hb : b ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (hc : 0 ≤ C)
    (sq : shortSquares K k b C) (heat : ∀ s ∈ Icc b 1, ∀ μ, heatRead K s μ)
    (couple : ShortOrder.{u} K k b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ A : ℝ, 0 ≤ A → ∀ f : State → ℝ, Measurable f →
      CombinedBound V (modulus Y cost (1/8)) f A →
      (∀ x, Integrable f (transition K k s x)) ∧ Measurable (act (transition K k s) f) ∧
      CombinedBound V (modulus Y cost (1/8)) (act (transition K k s) f) (D*A) := by
  let d := b ^ (-k) * Real.sqrt 128
  let L := 4 * (1+d+1+d)
  let D := max (Real.sqrt C) L
  have bp := hb.1
  have hl : 0 ≤ L := by unfold L d; positivity
  have hd : 0 ≤ D := (Real.sqrt_nonneg C).trans (le_max_left _ _)
  refine ⟨D,hd,?_⟩
  rintro s hs A _ f mf ⟨N,S,hn,hS,sum,dom,osc⟩
  have law := heat s hs
  have h := short_signed hc sq hs law mf hn dom
  have a (x : State) := short_restrict (bp.trans_le hs.1) law mf x (h x.val).1 (h x.val).2
  have l := short_osc bp hk hs law couple mf hS osc (fun x => (h x).1)
  refine ⟨fun x => (a x).1,measurable_act mf,N * Real.sqrt C,4*(S*(1+d+1+d)),
    by positivity,by unfold d; positivity,?_,fun x => (a x).2,l⟩
  calc
    _ = Real.sqrt C * N + L * S := by unfold L; ring
    _ ≤ D * N + D * S := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)
    _ ≤ D * A := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left sum hd

theorem short_orbit_holder {r : ℝ} {F : State → ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (hc : 0 ≤ C)
    (sq : shortSquares K k b C) (heat : ∀ s ∈ Icc b 1, ∀ μ, heatRead K s μ)
    (couple : ShortOrder.{u} K k b) (lim : discreteLimit K k b r (1/8) F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc b 1,
      spectralHolder (act (full K k s) (restoreZero 0 F)) L (1/8) := by
  obtain ⟨D,hd,h⟩ := short_combined_bound hb hk hc sq heat couple
  obtain ⟨_,mf,_,⟨S,hS,osc⟩,_,eig,_⟩ := lim
  have hF : CombinedBound V (modulus Y cost (1/8)) F (1+S) := by
    refine ⟨1,S,zero_le_one,hS,le_rfl,?_,osc⟩
    intro x
    rw [abs_of_nonneg (eig x).1,one_mul]
    exact (eig x).2.1
  refine ⟨D*(1+S),by positivity,?_⟩
  intro s hs
  obtain ⟨_,_,N,T,hn,_,sum,_,o⟩ := h s hs (1+S) (by positivity) F mf hF
  rw [full_restored (hb.1.trans_le hs.1) (heat s hs 0) mf k]
  intro μ ν
  have le : T ≤ D*(1+S) := (le_add_of_nonneg_left hn).trans sum
  exact (restore_osc o μ ν).trans ((mul_assoc _ _ _).le.trans
    ((mul_le_mul_of_nonneg_right le (charge_nonneg μ ν)).trans_eq (mul_assoc _ _ _).symm))

#check Unified.Theory09.ShortOrder
#print axioms Unified.Theory09.ShortOrder
#check Unified.Theory09.short_weight_mean
#print axioms Unified.Theory09.short_weight_mean
#check Unified.Theory09.short_signed
#print axioms Unified.Theory09.short_signed
#check Unified.Theory09.short_restrict
#print axioms Unified.Theory09.short_restrict
#check Unified.Theory09.short_pair_means
#print axioms Unified.Theory09.short_pair_means
#check Unified.Theory09.short_ordered
#print axioms Unified.Theory09.short_ordered
#check Unified.Theory09.short_osc
#print axioms Unified.Theory09.short_osc
#check Unified.Theory09.short_combined_bound
#print axioms Unified.Theory09.short_combined_bound
#check Unified.Theory09.short_orbit_holder
#print axioms Unified.Theory09.short_orbit_holder
#check Unified.Local17.Physical.shortSquares
#print axioms Unified.Local17.Physical.shortSquares
#check Unified.Local17.Physical.heatRead
#print axioms Unified.Local17.Physical.heatRead
#check Unified.Local17.Physical.distance_mean
#print axioms Unified.Local17.Physical.distance_mean
#check Unified.Local17.Physical.height_mean
#print axioms Unified.Local17.Physical.height_mean
#check Unified.Local17.Physical.mean_eighth
#print axioms Unified.Local17.Physical.mean_eighth
#check Unified.Local17.Physical.unordered
#print axioms Unified.Local17.Physical.unordered
#check Unified.Local17.Physical.full_restored
#print axioms Unified.Local17.Physical.full_restored
#check Unified.Local17.Physical.restore_osc
#print axioms Unified.Local17.Physical.restore_osc
#check Unified.Local17.Physical.discreteLimit
#print axioms Unified.Local17.Physical.discreteLimit
#check Unified.Local17.Physical.spectralHolder
#print axioms Unified.Local17.Physical.spectralHolder
#check Unified.Local17.Physical.transition
#print axioms Unified.Local17.Physical.transition
#check Unified.Local17.Physical.full
#print axioms Unified.Local17.Physical.full
#check Unified.Local17.CombinedBound
#print axioms Unified.Local17.CombinedBound
#check Unified.Local17.measurable_act
#print axioms Unified.Local17.measurable_act

end Unified.Theory09
