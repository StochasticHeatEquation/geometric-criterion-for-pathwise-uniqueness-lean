import CapWindow

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

theorem cleared_path (hx : FullAfter M N (fun _ => 0) T x X)
    (hy : After M N (fun _ => 0) (T+T) ((k:ℝ)+1) x Y) (hS : CoversActive M S T) :
    ∀ᵐ ω ∂P, ω ∈ clearMarks N S k → ∀ u ≤ T, X ω u = Y ω u := by
  have hK : 0 < (k:ℝ)+1 := by positivity
  let Q : Schedule M N ((k:ℝ)+1) (fun _ => 0) T :=
    actualSchedule (isStoppingTime_const F 0) (observations14 N) M hK T
  have hb (n : ℕ) (ω : Ω) : Q.time n ω ≤ T := by simpa using Q.bound n ω
  have step (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ clearMarks N S k → X ω (Q.time n ω) = Y ω (Q.time n ω) →
      ∀ t ∈ Icc (Q.time n ω) (Q.time (n+1) ω), X ω t = Y ω t := by
    obtain ⟨U,hu,bu,eu⟩ := cap_extension hx (Q.step n) hK (schedule_stop Q n) (schedule_ge Q n)
      (Q.bound _) (Q.idle _)
    have hv := cap_restart hK hy (schedule_stop Q n) (hb n)
    filter_upwards [eu,after_order (schedule_stop Q n) hK hu hv,
      after_order (schedule_stop Q n) hK hv hu,(Q.step n).one,clear_action N hS k]
      with ω he h₁ h₂ hq hclear hc hxy t ht
    have ht' : t ∈ Icc (Q.time n ω) (Q.time n ω + T) :=
      ⟨ht.1,ht.2.trans (schedule_span Q n ω)⟩
    have eq := le_antisymm (h₁ hxy.le t ht').1 (h₂ hxy.ge t ht').1
    rcases ht.2.lt_or_eq with hlt|e
    · exact (bu ω (show t ∈ Ico _ _ from ⟨ht.1,hlt⟩)).trans eq
    subst t
    rw [he,nextStart]
    rcases hq.endpt with hp|⟨hs,hp,hn,_⟩
    · rw [hp,raise_zero M hK]
      exact eq
    have hm : (Q.point n ω).1 ∈ Ioc 0 T := by
      rw [hp]
      exact ⟨bot_le.trans_lt hs,hb _ _⟩
    rw [hclear hc (Q.point n ω) hm hn]
    exact eq
  filter_upwards [ae_all_iff.mpr step] with ω hw hc
  have aux (n : ℕ) : ∀ t ≤ Q.time n ω, X ω t = Y ω t := by
    induction n with
    | zero =>
      intro t ht
      rw [Q.initial] at ht
      rw [show t = 0 from le_bot_iff.mp ht,hx.start,hy.start]
    | succ n ih =>
      intro t ht
      rcases le_total t (Q.time n ω) with h|h
      · exact ih t h
      exact hw n hc (ih _ le_rfl) _ ⟨h,ht⟩
  obtain ⟨n,hn⟩ := Q.done ω
  simpa only [hn,zero_add] using aux n

theorem cleared_realization (hx : Forever M N (fun _ => 0) x X)
    (hS : CoversActive M S T) (k : ℕ) :
    ∃ Y, After M N (fun _ => 0) (T+T) ((k:ℝ)+1) x Y ∧
      ∀ᵐ ω ∂P, ω ∈ clearMarks N S k → ∀ u ≤ T, X ω u = Y ω u := by
  have hτ : IsStoppingTime F (fun _ => ((0:ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const F _
  have ha : Measurable[hτ.measurableSpace] x := by
    have h := sample_vector (r := fun _ => (0:ℝ≥0)) hτ (hx T).adapted (hx T).paths
    simpa only [(hx T).start] using h
  obtain ⟨Y,hy⟩ := after_exists hτ N M (T+T) (show (0:ℝ) < k + 1 by positivity) ha
  exact ⟨Y,hy,cleared_path (hx T) hy hS⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.cleared_path
#print axioms Unified.Theory12.DC30.cleared_path
#check Unified.Theory12.DC30.cleared_realization
#print axioms Unified.Theory12.DC30.cleared_realization
