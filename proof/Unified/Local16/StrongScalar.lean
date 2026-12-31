import Unified.Local16.StrongWindow

/- A scalar testing interface on random starts. Only the prescribed
operator on the prescribed noise appears in each equation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Scalar_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot SheTheorem Gaussian Stable
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {b : Fixed a} {T : ℝ≥0} {ξ : Ω → State} {u : Paths.Field Ω}

def obsErr (T : ℝ≥0) (G : Mild.Source) (ξ : Ω → State) (u : Paths.Field Ω) (w : Ω) :=
  (∫ t in Ioc (0:ℝ) T, G.observe u w t) - pair (ξ w) (G.start T)

def WalshProbe (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ) (ξ : Ω → State)
    (u : Paths.Field Ω) :=
  ∀ T, ∀ G : Mild.Source, ∃ (hp : PredictableField F
      (integrand 1 (amplitude b.scheme γ u) (G.potential T)))
      (hl : LocallySquareIntegrable P (integrand 1 (amplitude b.scheme γ u) (G.potential T))),
    ∀ᵐ w ∂P, obsErr T G ξ u w = Real.sqrt 2 * localIntegral W hp hl T w

def JumpProbe {δ : Index} (D : MarkedPRM δ P F) (b : Fixed δ.val) (γ : ℝ)
    (ξ : Ω → State) (u : Paths.Field Ω) :=
  ∀ T, ∀ G : Mild.Source, ∃ I,
    Compensated D (timeMarkField 1 (amplitude b.scheme γ u) (G.potential T)) I ∧
    ∀ᵐ w ∂P, obsErr T G ξ u w = I T w

structure Readable (P : Measure Ω) (F : Filtration ℝ≥0 m) (ξ : Ω → State)
    (u : Paths.Field Ω) : Prop where
  past : Measurable[F 0] ξ
  pred : Paths.PredictableField F.predictable u
  finite : ∀ T, (∫⁻ w, eLpNorm (realField u w) 2 (Clock.spaceTime T) ∂P) ≠ ∞
  localOne : ∀ T, ∀ᵐ w ∂P, Integrable (Conv.field T u w) volume

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem scalar_read (h : Readable P F ξ u) {M : ℝ≥0 → Ω → Conv.Space}
    (he : ∀ G : Mild.Source, ∀ᵐ w ∂P, obsErr T G ξ u w = inner ℝ (Conv.test G) (M T w)) :
    ∀ᵐ w ∂P, Conv.Represents T (ξ w) u M w := by
  have hid : ∀ᵐ w ∂P, Conv.field T u w =ᵐ[volume] (Conv.init T (ξ w) + M T w : Conv.Space) := by
    refine Conv.separate (f:=Conv.field T u)
      (k:=fun w => ⇑(Conv.init T (ξ w) + M T w : Conv.Space))
      ((h.localOne T).mono fun _ hw => hw.locallyIntegrable)
      (.of_forall fun _ => (Lp.memLp _).locallyIntegrable (by norm_num)) fun G => ?_
    filter_upwards [h.localOne T,he G] with w hi hj
    rw [Conv.integral_field hi,← Conv.test_pair,inner_add_right,Conv.init_pair]
    exact sub_eq_iff_eq_add'.mp hj
  filter_upwards [hid] with w hw
  refine ⟨(Lp.memLp _).ae_eq hw.symm,hw,(Conv.field_ae hw).trans ?_⟩
  have add : (Conv.init T (ξ w) + M T w : Conv.Space) =ᵐ[Clock.spaceTime T]
      (⇑(Conv.init T (ξ w)) + ⇑(M T w)) := by
    rw [Conv.spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  filter_upwards [add,Conv.init_ae T (ξ w)] with z hz hi
  rw [hz,Pi.add_apply,hi]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem readable_clock (h : Readable P F ξ u) (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a 0 T (Conv.integrand T 1 (amplitude b.scheme γ u)) ω ≠ ∞ := by
  have hm : Measurable (fun w => eLpNorm (realField u w) 2 (Clock.spaceTime T)) := by
    simp_rw [norm_two h.pred]
    exact ((accrued_past h.pred 2 T).mono (F.le T) le_rfl).pow_const _
  have he : b.diff γ T u 0 = Conv.integrand T 1 (amplitude b.scheme γ u) := by
    have h0 : amplitude b.scheme γ (0 : Paths.Field Ω) = 0 := by
      funext t w y
      simp [amplitude,Fixed.scheme]
    rw [Fixed.diff,h0]
    funext t w y
    simp [Conv.integrand]
  have hz : Paths.PredictableField F.predictable (0 : Paths.Field Ω) := measurable_const
  filter_upwards [ae_lt_top hm (h.finite T)] with ω hf
  have hs : Same 0 u 0 ω := by simp [Same,Clock.spaceTime,Filter.EventuallyEq]
  have hb := clock_gap b ha ha' hg hg' (le_refl T) (show T ≤ 0+T by simp)
    h.pred hz hs
  rw [he, gap,show realField (0:Paths.Field Ω) ω = 0 from by funext z; simp [realField],
    sub_zero] at hb
  intro hinf
  rw [hinf,ENNReal.top_rpow_of_pos (by positivity)] at hb
  exact ENNReal.mul_ne_top (coeff_fin _ ha ha' _ _ _) hf.ne (top_le_iff.mp hb)

theorem walsh_window {W : WhiteNoise P F} {b : Fixed 2}
    (h : Readable P F ξ u) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (he : WalshProbe W b γ ξ u) :
    Unified.Local16.Strong.Window (.white W) b γ ξ u := by
  refine ⟨h.past.mono (F.le _) le_rfl,h.pred,h.finite,fun T => ?_⟩
  have hp := Conv.integrand_pred (amplitude_pred b.scheme γ h.pred) T 1
  have hc := readable_clock h b (by norm_num) le_rfl hg hg' T
  obtain ⟨M,j⟩ := Tail.walsh_exists Conv.basis W hp hc
  refine ⟨M,⟨hp,hc,j⟩,scalar_read h (M:=M) (T:=T) ?_⟩
  intro G
  obtain ⟨p,l,hh⟩ := he T G
  have js := j.scalarize (Conv.test G)
  rw [Conv.integrand_pair] at js
  obtain ⟨_,_,hs⟩ := js
  filter_upwards [hh,hs] with w hw hs' using hw.trans (hs' T).symm

theorem jump_window {δ : Index} {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (h : Readable P F ξ u) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (he : JumpProbe D b γ ξ u) :
    Unified.Local16.Strong.Window (.marked D) b γ ξ u := by
  refine ⟨h.past.mono (F.le _) le_rfl,h.pred,h.finite,fun T => ?_⟩
  have hp := Conv.integrand_pred (amplitude_pred b.scheme γ h.pred) T 1
  have hc := readable_clock h b (zero_lt_one.trans δ.property.1) δ.property.2.le hg hg' T
  obtain ⟨M,j⟩ := Tail.jump_exists Conv.basis D hp MeasurableSet.univ hc
  refine ⟨M,j,scalar_read h (M:=M) (T:=T) ?_⟩
  intro G
  obtain ⟨I,hi,hh⟩ := he T G
  have js := j.scalarize hp MeasurableSet.univ hc (Conv.test G)
  rw [Conv.jump_field] at js
  filter_upwards [hh,hi.unique js] with w hw hs using hw.trans (hs T)

open Couple
variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous] {p : Δ → Ω}

omit [F.IsRightContinuous] [F.IsComplete P] [G.IsRightContinuous] [G.IsComplete Q]
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem Readable.pull (x : Readable P F ξ u) (mp : MeasurePreserving p Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p) :
    Readable Q G (ξ ∘ p) (fun t z => u t (p z)) := by
  refine ⟨x.past.comp (ha _),Measurable.comp x.pred (pred_prod_lift ha),?_,
    fun T => mp.quasiMeasurePreserving.ae (x.localOne T)⟩
  intro T
  have hm : Measurable (fun w => eLpNorm (realField u w) 2 (Clock.spaceTime T)) := by
    simp_rw [norm_two x.pred]
    exact ((accrued_past x.pred 2 T).mono (F.le T) le_rfl).pow_const _
  exact ne_of_eq_of_ne (mp.lintegral_comp hm) (x.finite T)

private theorem white_probe_pull {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (mp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => W.value A (p z)) =ᵐ[Q] V.value A)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {K : ℝ≥0 → Δ → ℝ → ℝ} {E : Ω → ℝ}
    (a : PredictableField F H) (c : LocallySquareIntegrable P H)
    (h : ∀ᵐ w ∂P, E w = Real.sqrt 2 * localIntegral W a c T w)
    (hK : K = fun t z => H t (p z)) :
    ∃ (k : PredictableField G K) (l : LocallySquareIntegrable Q K),
      ∀ᵐ z ∂Q, E (p z) = Real.sqrt 2 * localIntegral V k l T z := by
  subst K
  refine ⟨white_pred ha a,white_local mp c,?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae h,walsh_lift mp ha he a c] with z hz hw
  exact hz.trans (congrArg (Real.sqrt 2 * ·) (hw T))

theorem WalshProbe.pull {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (x : WalshProbe W b γ ξ u)
    (mp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => W.value A (p z)) =ᵐ[Q] V.value A) :
    WalshProbe V b γ (ξ ∘ p) (fun t z => u t (p z)) := by
  intro T A
  obtain ⟨a,c,h⟩ := x T A
  exact white_probe_pull (W:=W) (V:=V) (T:=T)
    (H:=integrand 1 (amplitude b.scheme γ u) (A.potential T))
    (K:=integrand 1 (amplitude b.scheme γ (fun t z => u t (p z))) (A.potential T))
    (E:=obsErr T A ξ u) mp ha he a c h rfl

omit [F.IsRightContinuous] in
theorem JumpProbe.pull {δ : Index} {D : MarkedPRM δ P F} {J : MarkedPRM δ Q G}
    {b : Fixed δ.val} (x : JumpProbe D b γ ξ u)
    (mp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => D.count A (p z)) =ᵐ[Q] J.count A) :
    JumpProbe J b γ (ξ ∘ p) (fun t z => u t (p z)) := by
  intro T A
  obtain ⟨I,hI,h⟩ := x T A
  exact ⟨fun t z => I t (p z),compensated_lift mp ha he hI,mp.quasiMeasurePreserving.ae h⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.scalar_read
#print axioms Unified.Local16.Strong.scalar_read
#check @Unified.Local16.Strong.readable_clock
#print axioms Unified.Local16.Strong.readable_clock
#check @Unified.Local16.Strong.walsh_window
#print axioms Unified.Local16.Strong.walsh_window
#check @Unified.Local16.Strong.jump_window
#print axioms Unified.Local16.Strong.jump_window
#check @Unified.Local16.Strong.Readable.pull
#print axioms Unified.Local16.Strong.Readable.pull
#check @Unified.Local16.Strong.WalshProbe.pull
#print axioms Unified.Local16.Strong.WalshProbe.pull
#check @Unified.Local16.Strong.JumpProbe.pull
#print axioms Unified.Local16.Strong.JumpProbe.pull
