import DS5R18Early

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Front
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open SHEUnified.Group19.Killed (Right FixedPull)
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
open SHEUnified.L14Increment (strict_fixed rigidData)
open Unified.Gain37 (Quantitative physical_unit_gain full_small Endpoint)


variable {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ} {τ : ℝ}

open SHEUnified.PairFive.Separate (UniformWeights power power_lower weights_of_paper
  white_sites_iff_trials)
open SHEUnified.PairFive.Separate.Canonical (project from_late)

/-- Supply the first moment of the entire rectangle directly from the
    input witness before specializing L09's ticket to any one label. -/
theorem gaussian_meshes (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (paper : PaperWitness.{w} 2 γ M ρ G G')
    (job : GaussianGap γ ρ) (hm : μ ≠ 0) : WhiteMeshes.{0,0} γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ
  have ha : 1 < (2:ℝ) ∧ (2:ℝ) ≤ 2 := ⟨by norm_num,le_rfl⟩
  have ad : RootAux.Admissible 2 γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  have hu' : r < 1-power 2 γ := hu
  have param : SHEUnified.PairFive.Separate.Schedule (power 2 γ) ρ r β H q :=
    ⟨hr,hu',by linarith only [hu',power_lower ha hg],hlo,hhi,hq,hH,hβ⟩
  obtain ⟨L,hL,all⟩ := weights_of_paper.{0,w} ha hg paper hm param
  obtain ⟨b₀,hb,fee⟩ := all L le_rfl
  have lim : Tendsto s atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨I,hI,small⟩ := ((eventually_ge_atTop (3:ℕ)).and
    (lim.eventually (gt_mem_nhds (lt_min hb one_pos)))).exists
  have less : s I < 1 := (lt_min_iff.mp small).2
  obtain ⟨c,C,hc,hC,weights⟩ := fee (s I) (s_pos I) (lt_min_iff.mp small).1.le
  obtain ⟨ξ₀,d,A,R,p₀,hξ,hd,hA,hR,hp,actual⟩ :=
    project gate_actual hg hL (s_pos I) less hC
  have gate := actual A le_rfl
  have stop := late_of_gap hA job hm param hL hI hc hC weights hξ hd hR hp gate
  have trials := white_sites_iff_trials.mp (from_late ad weights less hc hξ hp gate stop)
  refine ⟨d,A,hd,hA,?_⟩
  intro U η K₀ f g hU hη hK pos
  obtain ⟨K,le,hk,D,Z,X,T,W,B,p,m,σ,pp,pm,ps,mesh,run,rect⟩ :=
    trials U η K₀ f g hU hη hK pos
  exact ⟨K,D,hk,Z,X,T,W,B,p,m,σ,le,pp,pm,ps,mesh,run,rect⟩

theorem free_supply (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} 2 γ M ρ G G') (job : GaussianGap γ ρ) :
    Supply γ ρ none :=
  fun _ hm => white_supply hm ⟨by norm_num,le_rfl,hg.1,hg.2⟩ (gaussian_meshes hg p job hm)

end DS5.RealRows.Front
