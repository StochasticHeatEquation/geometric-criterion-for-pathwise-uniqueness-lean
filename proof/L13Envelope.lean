import L13Regular

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Innovations
open OrderChain.Rank (H act)
open OrderChain.Smooth (Frame)
open OrderChain.Discrete (Mesh)
open OrderChain.Propagation (Simple Criterion residual)
open OrderChain.Spatial (steps additions heat heat_contract)
open OrderChain.Refinement (Time Ito innovation fixed freeze single)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {q : Mesh P} {R : Frame}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H} {b : ℝ≥0 → Ω → ℝ → ℝ}

variable {c : Inputs R P} (h : Simple F q) (u : Mild R W q hd g b X c)

variable (p : Partition q) (a : Approximation q b) (l : Regular q X)

lemma regular_read (l : Regular q X) (n j : ℕ) (i : Fin R.width) {r : ℝ}
    (hr : r ∈ Ioc 0 q.horizon) {z : Refinement.Random P}
    (hz : ⇑z =ᵐ[P] rule R q hd b X n j i r) :
    ∀ᵐ ω ∂P, z ω = steps hd q n j (act (Grid.g R q.b ω n j i) (l.repr (atNode q n j) ω)) -
      heat hd r.toNNReal (atNode q n (j+1)) (act (exactG R b r i ω) (l.repr r.toNNReal ω)) := by
  filter_upwards [hz,l.ae _ (in_time q n j),l.ae r.toNNReal ⟨bot_le,Real.toNNReal_mono hr.2⟩]
    with ω he h₁ h₂
  rw [he,h₁,h₂]
  rfl

include a p l in
lemma combined_limit (d : Diagonal hd) (i : Fin R.width) :
    ∀ᵐ r ∂volume, Tendsto (fun n => combined h u n i r) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb,hb'⟩ := limits h a R
  filter_upwards [strict_end p,a.conv,ae_all_iff.mpr fun n => combined_ae h u p n i]
    with r ht ha hz
  by_cases hr : r ∈ Ioc 0 q.horizon
  · have hx : Tendsto (fun n => l.repr (atNode q n (index q n r)))
        atTop (𝓝 (l.repr r.toNNReal)) :=
      (l.cont _ ⟨bot_le,Real.toNNReal_mono hr.2⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(node_close p hr).1,Eventually.of_forall
          fun n => in_time q n _⟩)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine random_limit (x:=fun n => l.repr (atNode q n (index q n r))) (X:=l.repr r.toNNReal)
      (G:=fun n ω => Grid.g R q.b ω n (index q n r) i) (g:=exactG R b r i)
      (S:=fun n => steps hd q n (index q n r))
      (T:=fun n => heat hd r.toNNReal (atNode q n (index q n r+1))) hC
      (fun n => step_meas h R n _ (selected p n hr).1 i)
      (fun ω => (measurable_const.mul (a.meas _ ω)).mul (R.meas i))
      (fun n ω => hb ω n _ i) (hb' r i) (fun n => heat_contract hd _ _)
      (fun n => heat_contract hd _ _) (heat_limit p d hr (ht hr)) ?_ hx
      (fun n => regular_read l n _ i hr ((hz n).1 hr))
    filter_upwards [ha hr] with ω hw
    filter_upwards [hw] with y hy
    exact (hy.const_mul (Real.sqrt 2)).mul_const (R.e i y)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hz n).2 hr).symm)

include a p l in
lemma combined_bound (i : Fin R.width) :
    ∃ B : ℝ, ∀ n, ∀ᵐ r ∂volume,
      ‖combined h u n i r‖ ≤ B * ‖indicatorConstLp (μ:=volume) 2
        (measurableSet_Ioc (a:=(0:ℝ)) (b:=q.horizon)) measure_Ioc_lt_top.ne (1:ℝ) r‖ := by
  obtain ⟨C,hC,hb,hb'⟩ := limits h a R
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn l.cont
  refine ⟨C*M + C*M,fun n => ?_⟩
  filter_upwards [combined_ae h u p n i,indicatorConstLp_coeFn (μ:=volume) (p:=2)
    (hs:=measurableSet_Ioc (a:=(0:ℝ)) (b:=q.horizon)) (hμs:=measure_Ioc_lt_top.ne)
    (c:=(1:ℝ))] with r hz hx
  rw [hx]
  by_cases hr : r ∈ Ioc 0 q.horizon
  · rw [indicator_of_mem hr,norm_one,mul_one]
    let j := index q n r
    let Y := l.repr (atNode q n j)
    let Z := l.repr r.toNNReal
    let A := fun ω => steps hd q n j (act (Grid.g R q.b ω n j i) (Y ω))
    have hm := step_meas h R n j (selected p n hr).1 i
    have hA : Measurable A := (steps hd q n j).continuous.measurable.comp
      (Spatial.measurable_act (G:=fun ω => Grid.g R q.b ω n j i)
        hm hC (fun ω => hb ω n j i) (Lp.stronglyMeasurable Y).measurable)
    have h₁ (ω) : ‖A ω‖ ≤ C * ‖Y ω‖ :=
      (heat_contract hd _ _ _).trans (Stability.act_norm
        (hm.comp (measurable_const.prodMk measurable_id)) hC (hb ω n j i) _)
    have h₂ := (Lp.memLp Y).of_le_mul (c:=C) hA.aestronglyMeasurable (ae_of_all _ h₁)
    let L := h₂.toLp _
    have h₃ : ‖L‖ ≤ C * ‖Y‖ := by
      apply random_bound hC
      filter_upwards [h₂.coeFn_toLp] with ω hw
      change ‖h₂.toLp _ ω‖ ≤ _
      rw [hw]
      exact h₁ ω
    have h₄ : ‖L - combined h u n i r‖ ≤ C * ‖Z‖ := by
      apply random_bound hC
      filter_upwards [Lp.coeFn_sub L (combined h u n i r),
        regular_read l n j i hr (hz.1 hr),h₂.coeFn_toLp] with ω he hv hl
      change L ω = _ at hl
      rw [he,Pi.sub_apply,hl,hv]
      unfold A Y
      rw [sub_sub_cancel]
      exact (heat_contract hd _ _ _).trans (Stability.act_norm
        ((measurable_const.mul (a.meas _ ω)).mul (R.meas i)) hC (hb' r i ω) _)
    have h₅ := norm_sub_le L (L - combined h u n i r)
    rw [sub_sub_cancel] at h₅
    exact h₅.trans (add_le_add
      (h₃.trans (mul_le_mul_of_nonneg_left (hM _ (in_time q n j)) hC))
      (h₄.trans (mul_le_mul_of_nonneg_left (hM r.toNNReal
        ⟨bot_le,Real.toNNReal_mono hr.2⟩) hC)))
  rw [hz.2 hr,indicator_of_notMem hr,norm_zero,norm_zero,mul_zero]

end OrderChain.Innovations
#check OrderChain.Innovations.combined_limit
#print axioms OrderChain.Innovations.combined_limit
#print axioms OrderChain.Innovations.combined_bound
