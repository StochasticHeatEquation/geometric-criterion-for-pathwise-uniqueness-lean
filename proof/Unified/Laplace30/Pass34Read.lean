import Unified.Laplace30.Pass34Site

/-! A single measurable readout of the full path on a common event.
For Gaussian inputs pass from the countable dense-time readouts to all
times by continuity. For marked inputs use the site mark measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Pass
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (sites seed SiteEquation zeroOutside cellMeasure)
open Theory12.DC30 (horizon horizon_pos horizon_cofinal)
open Unified.Laplace30.DualOrder.Lattice (Profile cone vector_mem)
set_option maxHeartbeats 460000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}

open TopologicalSpace
open Theory12.DC30 (whiteModel cellRecord WhiteRecord site_record MarkTape
  siteMarks siteMarks_meas tapePath tapePath_meas marked_at_vector)

abbrev WhiteTape (n : ℕ) := (t : ℝ≥0) → WhiteRecord n t

theorem dense_times (t : ℝ≥0) :
    ∃ r : ℕ → ℕ, Tendsto (fun j => denseSeq ℝ≥0 (r j)) atTop (𝓝 t) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_denseSeq ℝ≥0) t)
  choose r hr using hz
  exact ⟨r,by simp only [hr]; exact ht⟩

theorem white_path {W : WhiteNoise P F} {b : Fixed 2} {a : Admissible 2 γ}
    (h : Solves x X (.white W) b a) :
    let M := whiteModel (Nat.succ_pos (k+1)) b.pos
      ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le
    ∃ f : WhiteTape (k+2) → Theory11.Path (domain k), Measurable f ∧
      ∀ᵐ ω ∂P, X ω = f (fun t => cellRecord W M t ω) := by
  intro M
  obtain ⟨μ,J,_,g⟩ := h
  choose F₀ hm he using fun j i => site_record (Nat.succ_pos (k+1)) b.pos
    ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le g (denseSeq ℝ≥0 j) i
  choose r hr using dense_times
  let f (v : WhiteTape (k+2)) (t : ℝ≥0) (i : domain k) :=
    limUnder atTop (fun j => F₀ (r t j) i (v (denseSeq ℝ≥0 (r t j))))
  refine ⟨f,?_,?_⟩
  · refine Measurable.of_eval fun t => Measurable.of_eval fun i => ?_
    exact (StronglyMeasurable.limUnder (l := atTop) (fun j =>
      ((hm (r t j) i).comp (measurable_pi_apply _)).stronglyMeasurable)).measurable
  · filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)] with ω hw
    funext t i
    have hc := ((g 0 le_rfl).cont ω i).tendsto t
    have hd := hc.comp (hr t)
    change X ω t i = limUnder atTop
      (fun j => F₀ (r t j) i (cellRecord W M (denseSeq ℝ≥0 (r t j)) ω))
    exact (Tendsto.limUnder_eq (hd.congr'
      (Eventually.of_forall fun j => hw (r t j) i))).symm

def Readable (_x : Theory11.State (domain k)) (X : Ω → Theory11.Path (domain k)) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white W,b,a =>
    let M := whiteModel (Nat.succ_pos (k+1)) b.pos
      ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le
    ∃ f : WhiteTape (k+2) → Theory11.Path (domain k), Measurable f ∧
      ∀ᵐ ω ∂P, X ω = f (fun t => cellRecord W M t ω)
  | _,.marked N,b,a =>
    ∃ f : MarkTape (domain k) → Theory11.Path (domain k), Measurable f ∧
      ∀ᵐ ω ∂P, X ω = f (siteMarks (jumpModel b a k) (N.N ω))

theorem Solves.readable (h : Solves x X d b a) (hx : 0 ≤ x) :
    Readable x X d b a := by
  cases d with
  | white W => exact white_path (W:=W) (b:=b) (a:=a) h
  | @marked δ N =>
    let M := jumpModel b a k
    obtain ⟨U,_,_,hu,he,_⟩ := marked_at_vector N M x hx
    refine ⟨tapePath M δ x,tapePath_meas ..,?_⟩
    filter_upwards [hu _ h,he] with ω hz hw
    exact hz.symm.trans (funext hw)

end Unified.Laplace30.DualOrder.Pass
