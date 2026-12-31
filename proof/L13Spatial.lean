import L13HeatStep

/- Strong measurability in the spatial L² space via the smooth finite
   projections already constructed for the noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Spatial
open OrderChain.Rank (H act act_ae)
open OrderChain.Smooth (frame strong)
set_option maxHeartbeats 650000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Z : Type*} [MeasurableSpace Z] {x : Z → H} {L : ℝ}

lemma weak (h : ∀ u : H, Measurable fun z => ⟪u,x z⟫) : Measurable x := by
  apply measurable_of_tendsto_metrizable (f:=fun n z => (frame n).Q (x z))
  · intro n
    simp_rw [(frame n).expansion]
    exact Finset.measurable_fun_sum _ fun i _ => (h ((frame n).v i)).smul measurable_const
  exact tendsto_pi_nhds.mpr fun z => strong (x z)

theorem from_rows {g : Z → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (he : ∀ z, ⇑(x z) =ᵐ[volume] g z) : Measurable x := by
  apply weak
  intro u
  have hm : Measurable (fun p : Z × ℝ => u p.2 * g p.1 p.2) :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).mul hg
  have e : (fun z => ⟪u,x z⟫) = fun z => ∫ y, u y * g z y := by
    funext z
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he z] with y hy
    rw [Real.inner_apply,hy]
  rw [e]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

lemma varying (A : Z → H →L[ℝ] H) (hA : ∀ u, Measurable (fun z => A z u))
    (hx : Measurable x) : Measurable (fun z => A z (x z)) := by
  apply measurable_of_tendsto_metrizable (f:=fun n z => A z ((frame n).Q (x z)))
  · intro n
    simp_rw [(frame n).expansion,map_sum,map_smul]
    apply Finset.measurable_fun_sum
    intro i _
    exact ((show Continuous (fun v : H => ⟪(frame n).v i,v⟫) by fun_prop).measurable.comp hx).smul
      (hA _)
  exact tendsto_pi_nhds.mpr fun z =>
    ((A z).continuous.tendsto (x z)).comp (strong (x z))

variable {g : ℝ → ℝ}

def linear (hg : Measurable g) (hb : ∀ y, |g y| ≤ L) : H →ₗ[ℝ] H where
  toFun := act g
  map_add' u v := by
    apply Lp.ext
    filter_upwards [act_ae hg hb (u+v),act_ae hg hb u,act_ae hg hb v,Lp.coeFn_add u v,
      Lp.coeFn_add (act g u) (act g v)] with y h h1 h2 h3 h4
    rw [h,h4,Pi.add_apply,h1,h2,h3,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [act_ae hg hb (c • u),act_ae hg hb u,Lp.coeFn_smul c u,
      Lp.coeFn_smul c (act g u)] with y h h1 h2 h3
    change act g (c • u) y = (c • act g u) y
    rw [h,h3,Pi.smul_apply,h1,h2,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

def operator (hg : Measurable g) (hl : 0 ≤ L) (hb : ∀ y, |g y| ≤ L) : H →L[ℝ] H :=
  (linear hg hb).mkContinuous L (Stability.act_norm hg hl hb)

theorem measurable_act {G : Z → ℝ → ℝ} (hg : Measurable (Function.uncurry G))
    (hl : 0 ≤ L) (hb : ∀ z y, |G z y| ≤ L) (hx : Measurable x) :
    Measurable (fun z => act (G z) (x z)) := by
  have hm (z) : Measurable (G z) := hg.comp (measurable_const.prodMk measurable_id)
  let A := fun z => operator (hm z) hl (hb z)
  refine varying A (fun u => ?_) hx
  exact from_rows (g:=fun z y => G z y * u y)
    (hg.mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd))
    (fun z => act_ae (hm z) (hb z) u)

variable {A : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
open Unified.LinearInputs16.Unique

def heat (hd : KernelDom Q) (s t : ℝ≥0) : H →L[ℝ] H :=
  if hs : s < t then (HeatStep.rows hd hs).op else ContinuousLinearMap.id ℝ H

theorem heat_contract (hd : KernelDom Q) (s t : ℝ≥0) (u : H) : ‖heat hd s t u‖ ≤ ‖u‖ := by
  unfold heat
  split
  · exact HeatStep.Kernel.contract _ _
  exact le_rfl

theorem heat_order {A' : Unified.Theory10.Heat} {Q' : Unified.LinearInputs16.Rows A'}
    (hd : KernelDom Q) (hd' : KernelDom Q') (s t : ℝ≥0)
    (ho : s < t → ∀ x y, 0 ≤ Q.kernel (t,x) (s,y) ∧ Q.kernel (t,x) (s,y) ≤
       Q'.kernel (t,x) (s,y)) :
    Rank.Preserves (heat hd s t) (heat hd' s t) := by
  unfold heat
  split
  · rename_i h
    exact HeatStep.Kernel.order _ _ (ho h)
  exact fun _ _ hx h => ⟨hx,h⟩

lemma fixed_meas (hd : KernelDom Q) (t : ℝ≥0) (u : H) :
    Measurable (fun s => heat hd s t u) := by
  have hm : Measurable (fun p : (ℝ≥0 × ℝ) × ℝ =>
      Q.kernel (t,p.1.2) (p.1.1,p.2) * u p.2) :=
    (Q.meas.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
      ((NNReal.continuous_coe.measurable.comp measurable_fst.fst).prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  let g := fun s y => if s < t then ∫ z, Q.kernel (t,y) ((s:ℝ),z) * u z else u y
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  apply from_rows (g:=g) hg
  intro s
  by_cases hs : s < t
  · simp only [g,heat,dite_eq_left hs,ite_eq_left hs]
    exact HeatStep.Kernel.formula _ _
  simp only [g,heat,dite_eq_right hs,ite_eq_right hs]
  exact EventuallyEq.rfl

theorem heat_meas (hd : KernelDom Q) (t : ℝ≥0) {s : Z → ℝ≥0}
    (hs : Measurable s) (hx : Measurable x) :
    Measurable (fun z => heat hd (s z) t (x z)) :=
  varying (fun z => heat hd (s z) t) (fun u => (fixed_meas hd t u).comp hs) hx

end OrderChain.Spatial
#check OrderChain.Spatial.heat_meas
#print axioms OrderChain.Spatial.measurable_act
#print axioms OrderChain.Spatial.heat_order
#print axioms OrderChain.Spatial.heat_meas
