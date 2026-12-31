import K3Mass
import K3Positive
import Actual.Density
import Unified.MildIdentities
import Unified.RenewRectangle
import Unified.RenewWalsh
import Unified.Local17.WhitePole

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ι : Type*} [Countable ι]

def after (b : ℝ≥0) (u : Paths.Field Ω) : Paths.Field Ω := fun s ω => u (b+s) ω

abbrev later (F : Filtration ℝ≥0 m) (b : ℝ≥0) :=
  Unified.Shift.filtration (τ:=fun _ => b) (isStoppingTime_const F b)

theorem rectangle (W : WhiteNoise P F) (b : ℝ≥0) :
    Unified.Shift.RectShift (τ:=fun _ => b) (isStoppingTime_const F b)
      W (Unified.Shift.white W b) := by
  intro D s t hst
  change ∀ᵐ ω ∂P, W.value (Unified.Shift.box b (D.rectangle s t)) ω = _
  rw [Unified.Shift.box_rectangle]
  exact Unified.Shift.cell_rect W D _ _ (add_le_add_right hst _)

theorem post_probe (b T : ℝ≥0) (x γ : ℝ) (u : Paths.Field Ω) :
    (fun s ω y => ⟪(1:ℝ), Tail.window 0 T (pole T x γ (after b u)) s ω y⟫_ℝ) =
      stopField (fun _ => (T : WithTop ℝ≥0))
        (fun s ω y => SHEClosed.Actual.probe u γ ((b+T:ℝ≥0):ℝ) x (b+T) (b+s) ω y) := by
  funext s ω y
  by_cases h : s ∈ Ioc 0 T
  · have hb : b+s ∈ Ioc 0 (b+T) :=
      ⟨add_pos_of_nonneg_of_pos b.2 h.1,add_le_add_right h.2 _⟩
    simp only [Tail.window,ite_eq_left h,pole,after,Real.inner_apply,one_mul,
      stopField,WithTop.coe_le_coe,ite_eq_left (show 0 < s ∧ s ≤ T from h),
      SHEClosed.Actual.probe,Gaussian.integrand,Mild.onTime,indicator_of_mem hb,
      MildKernel.φ,NNReal.coe_add,add_sub_add_left_eq_sub]
  · simp only [Tail.window,ite_eq_right h,stopField,WithTop.coe_le_coe,
      ite_eq_right (show ¬ (0 < s ∧ s ≤ T) from h),inner_zero_right]

theorem start_heat (ξ : FiniteMeasure ℝ) {g : ℝ → ℝ} (ig : Integrable g)
    (ng : 0 ≤ᵐ[volume] g) (hξ : (ξ : Measure ℝ) =
      volume.withDensity (fun y => ENNReal.ofReal (g y))) (s x : ℝ) :
    HeatStart.evolve ξ s x = K s g x := by
  rw [HeatStart.evolve,hξ,
    integral_withDensity_eq_integral_toReal_smul₀ ig.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ng] with y hy
  rw [ENNReal.toReal_ofReal hy,smul_eq_mul,mul_comm]

theorem original_scalar (sol : Gaussian.Solution W γ μ X u)
    (b T : ℝ≥0) (ht : 0 < T) (x : ℝ) (basis : HilbertBasis ι ℝ ℝ)
    {g : Ω → ℝ → ℝ}
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) ∧ 0 ≤ᵐ[volume] g ω ∧
      (X b ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g ω y)))
    {M : ℝ≥0 → Ω → ℝ}
    {ph : Tail.Pred (later F b) (pole T x γ (after b u))}
    {h : ∀ᵐ ω ∂P, Tail.clock 2 0 T (pole T x γ (after b u)) ω ≠ ∞}
    (j : Tail.Walsh (Unified.Shift.white W b) basis ph h M) :
    ∀ᵐ ω ∂P, (SHEClosed.Actual.profile X
      (show 0 < b+T from add_pos_of_nonneg_of_pos b.2 ht) x ω : ℝ) =
      K (T:ℝ) (g ω) x + M T ω := by
  have hpos : 0 < b+T := add_pos_of_nonneg_of_pos b.2 ht
  have hr : (b:ℝ) < ((b+T:ℝ≥0):ℝ) := by
    rw [NNReal.coe_add]
    exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht)
  obtain ⟨p,l,he⟩ := ((SHEClosed.Actual.gaussian_terminal sol.weakSolution hpos).2 x).2
  obtain ⟨q,k,hb⟩ := sol.smoothed b hr x
  have pre := Unified.Shift.stopped_local W p l (τ:=fun _ => b)
    (isStoppingTime_const F b) q k
    (by simpa only [Unified.Local17.Poles.poleField,add_zero,SHEClosed.Actual.probe] using
      Unified.Local17.Poles.pole_restrict (ε:=0) (show b ≤ b+T from le_self_add) x γ u)
  have shift := (rectangle W b).localIntegral_shift p l
  obtain ⟨pr,lr,hm⟩ := j.scalarize (1:ℝ)
  have post := Unified.Shift.stopped_local (Unified.Shift.white W b)
    (Unified.Shift.realField (τ:=fun _ => b) (isStoppingTime_const F b) p)
    (Unified.Shift.local_shift (fun _ : Ω => b) l) (τ:=fun _ => T)
    (isStoppingTime_const _ T) pr lr (post_probe b T x γ u)
  filter_upwards [he,hb,pre,shift,hm,post,hg] with ω h1 h2 h3 h4 h5 h6 h7
  have heq := (h6 T).trans (h4 (min T T))
  have h8 := (h5 T).trans (congrArg (fun z : ℝ => Real.sqrt 2 * z) heq)
  simp only [Real.inner_apply,one_mul,min_self] at h8
  rw [h3 b,min_self] at h2
  have e : ((b+T:ℝ≥0):ℝ) - b = (T:ℝ) := by rw [NNReal.coe_add,add_sub_cancel_left]
  rw [e,start_heat _ h7.1 h7.2.1 h7.2.2] at h2
  rw [h1,h2,h8]
  ring

theorem slice_unique {Q : Measure Ω} [IsProbabilityMeasure Q]
    {V : Ω → Plane → ℝ≥0} (mu : Measurable (Function.uncurry V))
    (t : ℝ) {w : ℝ → Ω → ℝ≥0} (mw : Measurable (Function.uncurry w))
    (same : ∀ᵐ ω ∂Q, Paths.densityMeasure (fun y => V ω (t,y)) =
      Paths.densityMeasure (fun y => w y ω)) :
    ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q, V ω (t,x) = w x ω := by
  have mt : Measurable (fun p : Ω × ℝ => V p.1 (t,p.2)) :=
    mu.comp (show Measurable (fun p : Ω × ℝ => (p.1,t,p.2)) by fun_prop)
  have mt' : Measurable (fun p : Ω × ℝ => w p.2 p.1) := mw.comp measurable_swap
  apply (Measure.ae_ae_comm (p := fun ω x => V ω (t,x) = w x ω)
    (measurableSet_eq_fun mt mt')).mp
  filter_upwards [same] with ω hw
  have m₁ : Measurable (fun x => V ω (t,x)) := mt.comp (measurable_const.prodMk measurable_id)
  have m₂ : Measurable (fun x => w x ω) := mt'.comp (measurable_const.prodMk measurable_id)
  have H := (withDensity_eq_iff_of_sigmaFinite m₁.coe_nnreal_ennreal.aemeasurable
    m₂.coe_nnreal_ennreal.aemeasurable).mp hw
  filter_upwards [H] with y hy using ENNReal.coe_injective hy

#print axioms slice_unique
theorem tilted_reader (sol : Gaussian.Solution W γ μ X u)
    (b δ : ℝ≥0) (hd : 0 < δ) (basis : HilbertBasis ι ℝ ℝ)
    {f : AbsorptionSign.Test} (sf : HasCompactSupport (⇑f))
    {Q : Measure Ω} [IsProbabilityMeasure Q] [(later F b).IsComplete Q]
    (hq : Q ≪ P) (hp : P ≪ Q) (V : WhiteNoise Q (later F b))
    (hv : V.value = Theory05.Walsh.Noise.value (Unified.Shift.white W b) (control f δ))
    {g : Ω → ℝ → ℝ}
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) ∧ 0 ≤ᵐ[volume] g ω ∧
      (X b ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g ω y)))
    (η : ℝ → Ω → ℝ → ℝ)
    (noise : ∀ s : ℝ, 0 < s → ∀ x,
      ∃ (ph : Tail.Pred (later F b) (pole s.toNNReal x γ (after b u)))
        (h : ∀ᵐ ω ∂Q, Tail.clock 2 0 s.toNNReal (pole s.toNNReal x γ (after b u)) ω ≠ ∞)
        (L : ℝ≥0 → Ω → ℝ),
      Tail.Walsh V basis ph h L ∧ (fun ω => η s ω x) =ᵐ[Q] L s.toNNReal) :
    ∃ U : Ω → Plane → ℝ≥0, Measurable (Function.uncurry U) ∧
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ ω ∂Q, (X ((b:ℝ)+δ*t).toNNReal ω : Measure ℝ) =
        Paths.densityMeasure (fun y => U ω (t,y))) ∧
      (∀ᵐ ω ∂Q, Integrable (fun p => (U ω p : ℝ)) slab) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q,
        (U ω (t,x) : ℝ) = mild δ γ f (g ω) (fun p => U ω p) (t,x) + η (δ*t) ω x := by
  haveI : F.IsComplete Q := ⟨fun _ h t => Filtration.IsComplete.measurableSet_of_null (hp h) t⟩
  obtain ⟨U,mu,rep,hu⟩ := reader sol.paths hq b hd
  refine ⟨U,mu,rep,reader_integrable sol.paths hq b δ hd mu hu,?_⟩
  intro t ht
  have ht' := mul_pos (NNReal.coe_pos.mpr hd) ht.1
  let S := ((δ:ℝ)*t).toNNReal
  have hs : 0 < S := Real.toNNReal_pos.mpr ht'
  have he : (S:ℝ) = δ*t := Real.coe_toNNReal _ ht'.le
  have sum : ((b:ℝ)+δ*t).toNNReal = b+S := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg b) ht'.le),NNReal.coe_add,he]
  have pos : 0 < b+S := add_pos_of_nonneg_of_pos b.2 hs
  let w := SHEClosed.Actual.profile X pos
  have mw : Measurable (Function.uncurry w) :=
    (SHEClosed.Actual.gaussian_terminal sol.weakSolution pos).1.mono
      (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have eq : ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q, U ω (t,x) = w x ω := by
    apply slice_unique mu t mw
    have rep' := rep t ht
    rw [sum] at rep'
    have hdens := SHEClosed.Actual.gaussian_density sol.weakSolution pos
    filter_upwards [rep',hq.ae_le hdens] with ω hx hw
    exact hx.symm.trans hw
  filter_upwards [eq] with x hx
  obtain ⟨ph,h,L,j,hL⟩ := noise _ ht' x
  obtain ⟨M,hM⟩ := Tail.walsh_exists basis (Unified.Shift.white W b) ph (h.filter_mono hp.ae_le)
  have h0 := original_scalar sol b S hs x basis hg hM
  obtain ⟨N,hN,hv'⟩ := scalar (Unified.Shift.white W b) V hd ht basis f.continuous sf
    hq hv he ph (h.filter_mono hp.ae_le) hM (U:=fun ω p => U ω p)
    (hu.mono fun ω hω => hω.mono fun r hr => hr.mono fun y hy => congrArg NNReal.toReal hy) h0
  filter_upwards [hx,hv',hN.unique j,hL] with ω h1 h2 h3 h4
  change (U ω (t,x) : ℝ) = _ + η (δ*t) ω x
  rw [h1,show η (δ*t) ω x = L S ω from h4,← h3 S]
  exact h2

#print axioms tilted_reader
#print axioms rectangle
#print axioms post_probe
#print axioms start_heat
#print axioms original_scalar
end SHEUnified.K3.White