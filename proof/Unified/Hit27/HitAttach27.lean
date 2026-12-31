import G23OriginalLimit

/- Extraction on a single actual solution at each index. The original
   complete drivers have a common record law even when c varies.
   Specialization of G23OriginalLimit at 710c9d1 using RegDensity.tight_paths
   with c n. This file requires no joint family of solution paths. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HitLimit27
open G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1400000

open Group17.Noise
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (display path_meas field_known)
open SHEClosed.Actual.Limit (start)

variable {a γ : ℝ} {b : Regular a} {μ : State} {ν : ℕ → State}
    {D : Type} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D] [PolishSpace D]
    {r : ℕ → Run.{u} D}

theorem varying_attach {c : ℕ → Regular a} (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, (r n).input (c n) γ (ν n))
    (comm : ∀ n, (r n).S.P.map (r n).A = (r 0).S.P.map (r 0).A) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure ((r 0).S.Ω × Vec 1)), StrictMono φ ∧
      MeasurePreserving (old q) (Group17.Noise.law q) (r 0).S.P ∧
      TendstoInDistribution (fun n ω => ((r (φ n)).A ω,(r (φ n)).vec ω)) atTop
        (fun ω => ((r 0).A (old q ω),fields q ω)) (fun n => (r (φ n)).S.P)
        (Group17.Noise.law q) := by
  have ha : TendstoInDistribution (fun n => (r n).A) atTop (r 0).A
      (fun n => (r n).S.P) (r 0).S.P := by
    refine ⟨fun n => (r n).meas.aemeasurable,(r 0).meas.aemeasurable,?_⟩
    have hconst : Tendsto (fun _ : ℕ => ((r 0).S.P.map (r 0).A).toProbabilityMeasure)
        atTop (𝓝 ((r 0).S.P.map (r 0).A).toProbabilityMeasure) := tendsto_const_nhds
    have heq (n : ℕ) :
        ((r 0).S.P.map (r 0).A).toProbabilityMeasure =
        ((r n).S.P.map (r n).A).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (comm n).symm
    exact hconst.congr' (Eventually.of_forall heq)
  unfold Run.input at hs
  choose d hd using hs
  have ht := Group02.RegDensity.tight_paths (Ω := fun n => (r n).S.Ω)
    (P := fun n => (r n).S.P) (F := fun n => (r n).S.ℱ) (d := d) (c := fun n => (c n).val)
    (Z := fun n => (r n).X) (u := fun n => (r n).u) h hd
  exact Group17.Noise.joint_extension (Z := fun n => (r n).vec) (r 0).meas (fun n => (r n).meas)
    (fun n => measurable_pi_iff.mpr fun _ => path_meas
      (Group02.RegDensity.pred (hd n)) (Group02.RegDensity.represented (hd n)))
    (tight_countable fun _ => ht) ha (tight_of_distribution ha)

/-- Extend at the first original white-noise space, using the full rational
record, then pass each rational-cut independence identity to the new law. -/
theorem varying_white {r : ℕ → Run.{u} WhiteData} {c : ℕ → Regular 2}
    (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, White (c n) γ (ν n) (r n)) :
    ∃ (φ : ℕ → ℕ) (q : Run.{u} WhiteData), StrictMono φ ∧ OnWhite q ∧
      JointRaw (r ∘ φ) q := by
  have hin n := white_input (hs n)
  choose W hW using fun n => (hs n).2
  obtain ⟨φ,q,hφ,hy,hl⟩ := varying_attach h hin (by
    intro n
    rw [(hW n).2,(hW 0).2]
    exact white_same (W n) (W 0))
  have hi : WhiteCuts (W 0) (Group17.Noise.law q) (fields q) (old q) := by
    intro s hs'
    have hf : Continuous (atCut 1 (s:ℝ).toNNReal (whiteProj (.past s))) :=
      (continuous_pi fun i => (pastField_cont _).comp
        ((continuous_apply i).comp continuous_snd)).prodMk
        ((cont_white (.past s)).comp continuous_fst)
    have he (n : ℕ) (c : Side) : whiteProj c ∘ (r n).A = whiteArray (W n) c := by
      rw [(hW n).2]
      rfl
    have hc := pass_factor hf ((cont_white (.future s)).comp continuous_fst) hl (by
      intro n
      have hp : Measurable[(r (φ n)).S.ℱ (s:ℝ).toNNReal]
          (whiteProj (.past s) ∘ (r (φ n)).A) := by
        rw [he]; exact white_past (W (φ n)) s hs'
      have hu : Measurable[futureNoise (W (φ n)).value (s:ℝ).toNNReal]
          (whiteProj (.future s) ∘ (r (φ n)).A) := by
        rw [he]; exact white_future_meas (W (φ n)) s hs'
      exact indep_of_indep_of_le ((W (φ n)).future _)
        ((vec_past (hin (φ n)) _).prodMk hp).comap_le hu.comap_le)
    rw [(hW 0).2] at hc
    exact hc
  let J := whiteFil (W 0) hy (fields_meas q)
  let V := Group17.Noise.liftedWhite (W 0) hy (fields_meas q) hi
  let S : G23.JointLaw.Space.{u} := {Ω := Lift q, P := Group17.Noise.law q, ℱ := J}
  let v := display (coord (fields q) 0)
  let l : Run.{u} WhiteData := ⟨S,fun _ _ => 0,v,whiteRecord V,white_meas V⟩
  have hr : Represents (Group17.Noise.law q) (fields q) J := Group17.Noise.represents _ _
  refine ⟨φ,l,hφ,⟨⟨(hr 0).1,(hr 0).2.2.1⟩,V,rfl⟩,?_⟩
  have hpath : l.field = coord (fields q) 0 := (hr 0).2.1
  have harray : l.A = (r 0).A ∘ old q := by rw [(hW 0).2]; rfl
  have hraw : l.raw = forgetVec ∘ (fun ω => ((r 0).A (old q ω),fields q ω)) := by
    funext ω
    rw [Run.raw,hpath,harray]
    rfl
  unfold JointRaw
  rw [hraw]
  exact hl.continuous_comp forgetVec_cont

/-- All rational counts and compensated boxes stay attached to the lifted
point measure. The equality for boxes holds on a common conull event. -/
theorem varying_marked {α : Stable.Index} {r : ℕ → Run.{u} MarkedData}
    {c : ℕ → Regular α.val}
    (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, Marked α (c n) γ (ν n) (r n)) :
    ∃ (φ : ℕ → ℕ) (q : Run.{u} MarkedData), StrictMono φ ∧ OnMarked α q ∧
      JointRaw (r ∘ φ) q := by
  have hin n := marked_input (hs n)
  choose B hB using fun n => (hs n).2
  obtain ⟨φ,q,hφ,hy,hl⟩ := varying_attach h hin (by
    intro n
    rw [(hB n).2,(hB 0).2]
    exact marked_same (B n) (B 0))
  have hi : MarkCuts (B 0) (Group17.Noise.law q) (fields q) (old q) := by
    intro s hs'
    have he (n : ℕ) (c : Side) :
        Measurable[evaluations (B n) c] (Group17.StableArray.project c ∘ (r n).A) := by
      rw [(hB n).2,project_fullArray]
      exact fullArray_meas_eval (B n) c
    have hc := Group17.Noise.cut_from_driver (A := fun n => (r (φ n)).A) (Z := fun n => (r (φ n)).vec)
      (Y := (r 0).A ∘ old q) (X := fields q)
      (fun n => B (φ n)) s hs' (cont_proj (.past s)) (cont_proj (.future s))
      (fun n => vec_past (hin (φ n)) _) (fun n => he (φ n) (.past s))
      (fun n => he (φ n) (.future s)) hl
    rw [(hB 0).2] at hc
    exact hc
  let J := markFil (B 0) hy (fields_meas q)
  let V := Group17.Noise.liftedPRM (B 0) hy (fields_meas q) hi
  let S : G23.JointLaw.Space.{u} := {Ω := Lift q, P := Group17.Noise.law q, ℱ := J}
  let v := display (coord (fields q) 0)
  let l : Run.{u} MarkedData := ⟨S,fun _ _ => 0,v,fullArray V .all,fullArray_meas_filtered V .all⟩
  have hr : Represents (Group17.Noise.law q) (fields q) J := Group17.Noise.represents _ _
  refine ⟨φ,l,hφ,⟨⟨(hr 0).1,(hr 0).2.2.1⟩,V,rfl⟩,?_⟩
  have hpath : l.field = coord (fields q) 0 := (hr 0).2.1
  have harray : (r 0).A ∘ old q =ᵐ[Group17.Noise.law q] l.A := by
    rw [(hB 0).2]
    exact Group17.Noise.exact_full (B 0) hy (fields_meas q) hi .all
  unfold JointRaw
  refine (hl.continuous_comp forgetVec_cont).congr (fun _ => .refl _ _) ?_
  filter_upwards [harray] with ω hw
  exact Prod.ext (congrFun hpath.symm ω) hw

end HitLimit27
