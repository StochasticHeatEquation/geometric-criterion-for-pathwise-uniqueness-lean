import Unified.Theory05.GridStieltjes

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

theorem prim_same {a b g h : ℝ≥0 → ℝ}
    (ma : Monotone a) (ca : Continuous a) (cg : Continuous g)
    (mb : Monotone b) (cb : Continuous b) (ch : Continuous h)
    (ha : ∀ u ≤ t, a u = b u) (hg : ∀ u ≤ t, g u = h u) :
    primitive a g t = primitive b h t := by
  let M := mesh (show (0:ℝ≥0) ≤ t from bot_le)
  have he : M.total (fun u v => g u * (a v - a u)) = M.total (fun u v => h u * (b v - b u)) := by
    funext k
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_,h1,h2⟩ := M.ends k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    dsimp only
    rw [ha _ h2,ha _ (h1.trans h2),hg _ (h1.trans h2)]
  have hl := approx M ma ca cg
  rw [he] at hl
  have hz (p f : ℝ≥0 → ℝ) : primitive p f 0 = 0 := by simp [primitive]
  simpa only [hz,sub_zero] using tendsto_nhds_unique hl (approx M mb cb ch)

theorem flat {a g : ℝ≥0 → ℝ} (hm : Monotone a) (hc : Continuous a)
    (hg : Continuous g) (hst : s ≤ t) (he : a s = a t) :
    primitive a g t = primitive a g s := by
  have hv (k) : (mesh hst).total (fun u v => g u * (a v - a u)) k = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1,h2,h3⟩ := (mesh hst).ends k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have e := le_antisymm (hm h2) ((hm h3).trans (he.symm.trans_le (hm h1)))
    dsimp only
    rw [e,sub_self,mul_zero]
  exact sub_eq_zero.mp (tendsto_nhds_unique ((approx (mesh hst) hm hc hg).congr hv)
    tendsto_const_nhds)

def timeCap (v : WithTop ℝ≥0) (u : ℝ≥0) := (min (u : WithTop ℝ≥0) v).untopA

theorem cap_coe (v : WithTop ℝ≥0) (u : ℝ≥0) :
    (timeCap v u : WithTop ℝ≥0) = min (u : WithTop ℝ≥0) v := by
  have hn : min (u : WithTop ℝ≥0) v ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top u)).ne
  rw [timeCap,WithTop.untopA_eq_untop hn,WithTop.coe_untop]

theorem cap_mono (v : WithTop ℝ≥0) : Monotone (timeCap v) := by
  intro u w huw
  rw [← WithTop.coe_le_coe,cap_coe,cap_coe]
  exact min_le_min (WithTop.coe_le_coe.mpr huw) le_rfl

theorem cap_cont (v : WithTop ℝ≥0) : Continuous (timeCap v) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hn : min (u : WithTop ℝ≥0) v ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top u)).ne
  exact (WithTop.tendsto_untopA hn).comp
    (WithTop.continuous_coe.continuousAt.tendsto.min tendsto_const_nhds)

theorem stopped_primitive {a g : ℝ≥0 → ℝ} (hm : Monotone a) (hc : Continuous a)
    (hg : Continuous g) (v : WithTop ℝ≥0) (u : ℝ≥0) :
    primitive (a ∘ timeCap v) (g ∘ timeCap v) u = primitive a g (timeCap v u) := by
  have he (r) (h : r ≤ timeCap v u) : timeCap v r = r := by
    apply WithTop.coe_injective
    rw [cap_coe,min_eq_left]
    exact (WithTop.coe_le_coe.mpr h).trans ((cap_coe v u).trans_le (min_le_right ..))
  have hb : timeCap v u ≤ u := WithTop.coe_le_coe.mp ((cap_coe v u).trans_le (min_le_left ..))
  have m' := hm.comp (cap_mono v)
  have c' := hc.comp (cap_cont v)
  have g' := hg.comp (cap_cont v)
  exact (flat m' c' g' hb (congrArg a (he _ le_rfl))).trans
    (prim_same m' c' g' hm hc hg (fun r h => congrArg a (he r h)) (fun r h => congrArg g (he r h)))

omit m in
theorem stopped_correct (f : RealTest) {ω : Ω}
    (hm : Monotone (fun u => q u ω)) (hc : Continuous (fun u => q u ω))
    (hx : Continuous (fun u => X u ω)) (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0) :
    f.correct (stoppedProcess X τ) (stoppedProcess q τ) u ω =
      stoppedProcess (f.correct X q) τ u ω := by
  have hg : Continuous (fun r => f.drift (q r ω) (X r ω)) :=
    (f.ca.add (f.cxx.div_const 2)).comp (hc.prodMk hx)
  exact congrArg (fun w => f.f (stoppedProcess q τ u ω) (stoppedProcess X τ u ω) - w)
    (stopped_primitive hm hc hg (τ ω) u)

#print axioms stopped_correct
end Theory05.Walsh.Grid
