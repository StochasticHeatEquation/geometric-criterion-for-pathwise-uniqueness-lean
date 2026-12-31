import DS5StopCover

/-! The stopped payment on the exceptional event is controlled by twice
    the genuine terminal mass on that same event. Deterministic-time
    domination suffices because the stopped pairing is read from the right. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable SheTheorem
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 2200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ}
    {p : Trial P F q H a K A h}

def PairRight (p : Trial P F q H a K A h) : Prop :=
  ∀ᵐ w ∂P, ∀ t ∈ Ico p.t (2:ℝ≥0),
    Tendsto (fun r => p.X 2 r w) (𝓝[>] t) (𝓝 (p.X 2 t w))

theorem exit_test (hrc : PairRight p)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (hl : ∀ w, (p.t : WithTop ℝ≥0) ≤ τ w)
    (hz : Martingale (fun s : Icc p.t (2:ℝ≥0) => stoppedProcess (p.X 2) τ s.val)
      (Group06.Disjoint.interval F p.t 2) P) :
    (∫ w in {w | τ w < ((2:ℝ≥0) : WithTop ℝ≥0)}, stoppedProcess (p.X 2) τ 2 w ∂P) ≤
      2 * ∫ w in {w | τ w < ((2:ℝ≥0) : WithTop ℝ≥0)}, p.M 2 w ∂P := by
  let Z := stoppedProcess (p.X 2) τ
  let B := {w | τ w < ((2:ℝ≥0) : WithTop ℝ≥0)}
  let E := fun t : ℝ≥0 => {w | τ w < (t : WithTop ℝ≥0)} ∩
    {w | Z t w / 2 < p.X 2 t w}
  let top : Icc p.t (2:ℝ≥0) := ⟨2,p.time,le_rfl⟩
  have im : Integrable (p.M 2) P := p.mart.integrable top
  have iz : Integrable (Z 2) P := hz.integrable top
  have ma : MeasurableSet B := F.le 2 _ (ht.measurableSet_lt 2)
  have em (t) (h : t ∈ Icc p.t 2) : MeasurableSet[F t] (E t) := by
    have mz : Measurable[F t] (Z t) := (hz.stronglyAdapted ⟨t,h⟩).measurable
    exact (ht.measurableSet_lt t).inter (measurableSet_lt (mz.div_const 2)
      (p.xm 2 top.property t h))
  have eq (t : ℝ≥0) {w : Ω} (h : τ w < (t : WithTop ℝ≥0)) : Z t w = p.X 2 (τ w).untopA w := by
    simp only [Z,stoppedProcess,min_eq_right h.le]
  let f := fun w => Z 2 w - 2 * p.M 2 w
  have est : (∫ w in B, f w ∂P) ≤ 0 := by
    refine stop_cover (F:=F) (iz.sub (im.const_mul 2)) p.t E em ?_ ma ?_ ?_
    · intro t h D md sub
      have hstep : (∫ w in D, Z 2 w ∂P) ≤ ∫ w in D, 2 * p.M t w ∂P := by
        refine integral_mono_ae iz.integrableOn
          ((p.mart.integrable ⟨t,h⟩).const_mul 2).integrableOn ?_
        filter_upwards [ae_restrict_mem (F.le t _ md),ae_restrict_of_ae (p.bound 2 top.property t h),
          ae_restrict_of_ae (p.dom t h)] with w hw hb hd
        have he : τ w < (t : WithTop ℝ≥0) := (sub hw).1
        have lx : Z t w / 2 < p.X 2 t w := (sub hw).2
        have last : τ w < ((2:ℝ≥0) : WithTop ℝ≥0) := he.trans_le (WithTop.coe_le_coe.mpr h.2)
        have hx := (lx.trans_le (hb.trans hd))
        change Z 2 w ≤ 2 * p.M t w
        rw [eq 2 last,← eq t he]
        linarith
      rw [integral_const_mul,p.mart.setIntegral_eq (i:=⟨t,h⟩) (j:=top)
        (show (⟨t,h⟩ : Icc p.t (2:ℝ≥0)) ≤ top from h.2) md] at hstep
      rw [integral_sub' iz.integrableOn (im.const_mul 2).integrableOn,integral_const_mul]
      exact sub_nonpos.mpr hstep
    · exact fun _ h _ hw => lt_of_lt_of_le hw.1 (WithTop.coe_le_coe.mpr h.2)
    · filter_upwards [hrc,p.mn 2 top.property] with w right hn
      intro hw hp
      have hτ : τ w < ((2:ℝ≥0) : WithTop ℝ≥0) := hw
      have nz : τ w ≠ ⊤ := (hτ.trans (WithTop.coe_lt_top _)).ne
      let t := (τ w).untopA
      have he : (t : WithTop ℝ≥0) = τ w := by
        unfold t
        rw [WithTop.untopA_eq_untop nz,WithTop.coe_untop]
      have h1 : p.t ≤ t := WithTop.coe_le_coe.mp ((hl w).trans_eq he.symm)
      have h2 : t < 2 := WithTop.coe_lt_coe.mp (he.trans_lt hτ)
      change 0 < Z 2 w - 2 * p.M 2 w at hp
      rw [eq 2 hτ] at hp
      change 0 ≤ p.M 2 w at hn
      have pos : p.X 2 t w / 2 < p.X 2 t w := by unfold t; linarith
      have near : {s | p.X 2 t w / 2 < p.X 2 s w} ∈ 𝓝[>] t :=
        (right t ⟨h1,h2⟩).eventually (lt_mem_nhds pos)
      obtain ⟨b,hb,hI⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h2).mp near
      obtain ⟨n,h⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.mpr (lt_min (show t < b from hb) h2))
      have hτn : τ w < (denseSeq ℝ≥0 n : WithTop ℝ≥0) :=
        he.symm.trans_lt (WithTop.coe_lt_coe.mpr h.1)
      refine ⟨n,⟨h1.trans h.1.le,(lt_min_iff.mp h.2).2.le⟩,hτn,?_⟩
      change Z (denseSeq ℝ≥0 n) w / 2 < p.X 2 (denseSeq ℝ≥0 n) w
      rw [eq _ hτn]
      exact hI ⟨h.1,(lt_min_iff.mp h.2).1⟩
  unfold f at est
  rw [integral_sub iz.integrableOn (im.const_mul 2).integrableOn,integral_const_mul] at est
  exact sub_nonpos.mp est

#print axioms exit_test
end DS5.Cut
