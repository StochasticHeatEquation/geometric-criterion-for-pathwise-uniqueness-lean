import Unified.LinearInputs16.AnalyticBridge
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10 Unified.Conv SHEUnified.R2
open scoped Unified.Conv

theorem analyticKernel_joint (D : Option (ℝ × ℝ)) : Measurable (fun p : (ℝ × ℝ) × ℝ => analyticKernel D p.1.1 p.1.2 p.2) := by
  cases D with
  | none => exact heatMeas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  | some I =>
    have hm (n : ℕ) : Measurable (fun p : (ℝ×ℝ)×ℝ => dirichletTerm I.1 I.2 p.1.1.toNNReal p.1.2 n p.2) := by
      have ht : Measurable (fun p : (ℝ×ℝ)×ℝ => (p.1.1.toNNReal:ℝ)) := by
        exact NNReal.continuous_coe.measurable.comp (measurable_fst.fst.real_toNNReal)
      have hd : Measurable (fun p : (ℝ×ℝ)×ℝ => dirichletDecay I.1 I.2 p.1.1.toNNReal n) := by
        unfold dirichletDecay
        exact Real.continuous_exp.measurable.comp ((ht.neg.mul measurable_const).div_const _)
      exact (hd.mul ((dirichletMode_continuous I.1 I.2 n).measurable.comp measurable_fst.snd)).mul
        ((dirichletMode_continuous I.1 I.2 n).measurable.comp measurable_snd)
    have hs : Measurable (fun p : (ℝ×ℝ)×ℝ => dirichletSeries I.1 I.2 p.1.1.toNNReal p.1.2 p.2) :=
      measurable_const.mul (Measurable.tsum hm)
    have hK : Measurable (fun p : (ℝ×ℝ)×ℝ => analyticDirichletKernel I.1 I.2 p.1.1.toNNReal p.1.2 p.2) :=
      Measurable.ite ((measurable_fst.snd measurableSet_Ioo).inter (measurable_snd measurableSet_Ioo)) hs measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) hK measurable_const

theorem stableKernel_joint (D : Option (ℝ × ℝ)) :
    Measurable (fun p : (ℝ×ℝ)×ℝ => stableKernel D p.1.1 p.1.2 p.2) := by
  cases D with
  | none => exact heatMeas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  | some I => exact (openInterval I).density_meas canonicalWiener

theorem stable_atom_analytic (D : Option (ℝ × ℝ)) (hD : ValidDomain D) (T r : ℝ≥0) (y : ℝ) :
    ⇑((stableHeat D).atom T r y) =ᵐ[volume] fun p : ℝ×ℝ =>
      if (r:ℝ) < p.1 ∧ p.1 < (T:ℝ) then analyticKernel D (p.1-r) y p.2 else 0 := by
  apply (stable_heat_kernel D T r y).trans
  let f : ℝ×ℝ → ℝ := fun p => if (r:ℝ) < p.1 ∧ p.1 < (T:ℝ) then stableKernel D (p.1-r) y p.2 else 0
  let g : ℝ×ℝ → ℝ := fun p => if (r:ℝ) < p.1 ∧ p.1 < (T:ℝ) then analyticKernel D (p.1-r) y p.2 else 0
  change f =ᵐ[volume] g
  have hcomp : Measurable (fun p : ℝ×ℝ => ((p.1-(r:ℝ),y),p.2)) :=
    ((measurable_fst.sub_const _).prodMk measurable_const).prodMk measurable_snd
  have hf : Measurable f := Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const))
      ((stableKernel_joint D).comp hcomp) measurable_const
  have hg : Measurable g := Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const))
      ((analyticKernel_joint D).comp hcomp) measurable_const
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).mpr
  filter_upwards with s
  by_cases hs : (r:ℝ) < s ∧ s < (T:ℝ)
  · filter_upwards [stableKernel_eq_analytic D hD (sub_pos.mpr hs.1) y] with z hz
    simp only [f,g,hs,ite_true,hz]
  · filter_upwards with z
    simp only [f,g,hs,ite_false]

theorem analyticRows_ae (D : Option (ℝ × ℝ)) (hD : ValidDomain D) (p : ℝ×ℝ) :
    (fun q : ℝ×ℝ => analyticKernel D (p.1-q.1) p.2 q.2) =ᵐ[volume] (stableRows D).kernel p := by
  have hf : Measurable (fun q : ℝ×ℝ => analyticKernel D (p.1-q.1) p.2 q.2) :=
    (analyticKernel_joint D).comp (((measurable_const.sub measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hg : Measurable ((stableRows D).kernel p) := (stableRows D).meas.comp ((measurable_const (a:=p)).prodMk measurable_id)
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).mpr
  filter_upwards with s
  cases D with
  | none => filter_upwards with z; rfl
  | some I =>
    by_cases hs : s < p.1
    · filter_upwards [canonical_density_analytic (hD I rfl) (sub_pos.mpr hs) p.2] with z hz
      change (if 0 < p.1-s then analyticDirichletKernel I.1 I.2 (p.1-s).toNNReal p.2 z else 0) =
        if s < p.1 then (openInterval I).density canonicalWiener (p.1-s,p.2) z else 0
      rw [if_pos (sub_pos.mpr hs),if_pos hs]
      exact hz.symm
    · filter_upwards with z
      change (if 0 < p.1-s then analyticDirichletKernel I.1 I.2 (p.1-s).toNNReal p.2 z else 0) =
        if s < p.1 then (openInterval I).density canonicalWiener (p.1-s,p.2) z else 0
      rw [if_neg (fun h => hs (sub_pos.mp h)),if_neg hs]

def analyticRows (D : Option (ℝ × ℝ)) (hD : ValidDomain D) : Rows (stableHeat D) where
  kernel p q := analyticKernel D (p.1-q.1) p.2 q.2
  meas := (analyticKernel_joint D).comp (((measurable_fst.fst.sub measurable_snd.fst).prodMk measurable_fst.snd).prodMk measurable_snd.snd)
  read p hp := ((analyticRows_ae D hD p).filter_mono (ae_mono (time_le _))).trans ((stableRows D).read p hp)

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.stable_atom_analytic
#print axioms Unified.LinearInputs16.analyticRows
