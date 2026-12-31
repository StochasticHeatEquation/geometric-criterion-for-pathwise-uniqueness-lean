import Unified.L15Boundary.TrialSupply

/-! Select one finite experiment below each prescribed error. The
constants are fixed before the error. No sequence or compactness
hypothesis remains in this formulation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16 DS5.Grid.AtTwoProof
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512



variable {γ k β H q b A : ℝ} {hq : 2 < q} {μ : State} {j : Stable.Index}

def WhiteSites (γ k β H q b A : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ (R K₀ : ℝ) (f g : ℝ → ℝ), 0 < R → 1 ≤ K₀ →
    (∀ h, 0 < f h ∧ 0 < g h) →
    ∃ K : ℝ, K₀ ≤ K ∧ ∃ (hk : 0 < K) (D : ℝ) (L : ℝ≥0) (p₀ m₀ : ℝ),
    0 < p₀ ∧ 0 < m₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (z : Stage.{u,w} q H (k+1/2) β K A D hq hk)
        (X : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (G : GaussianAt z),
        z.h < ε ∧ WhiteExperiment z X T G γ (f z.h) (g z.h) k b R p₀ μ ∧
        Rectangle z T L m₀

theorem white_sites_iff_trials :
    WhiteSites.{u,w} γ k β H q b A hq μ ↔ WhiteTrials.{u,w} γ k β H q b A hq μ := by
  constructor
  · intro sites R η K₀ f g hR _ hK hfg
    obtain ⟨K,big,hp,D,L,p₀,m₀,hs,hm,site⟩ := sites R K₀ f g hR hK hfg
    choose Z X T G spec using fun n : ℕ => site ((1/2:ℝ)^n) (by positivity)
    have mesh : Tendsto (fun n => (Z n).h) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
        (fun n => (Z n).hh.le) (fun n => (spec n).1.le)
    exact ⟨K,big,hp,D,Z,X,T,G,L,p₀,m₀,1,hs,hm,one_pos,mesh,
      fun n _ => (spec n).2.1,fun n _ => (spec n).2.2⟩
  · intro trial R K₀ f g hR hK hfg
    obtain ⟨K,big,hp,D,Z,X,T,G,L,p₀,m₀,σ,hs,hm,hσ,mesh,run,rect⟩ :=
      trial R 1 K₀ f g hR one_pos hK hfg
    refine ⟨K,big,hp,D,L,p₀,m₀,hs,hm,?_⟩
    intro ε hε
    obtain ⟨n,hn⟩ := (mesh.eventually (gt_mem_nhds (lt_min hε (lt_min hσ one_pos)))).exists
    have small := lt_min_iff.mp hn
    exact ⟨Z n,X n,T n,G n,small.1,run n small.2,rect n small.2⟩

theorem white_supply_iff_sites (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hm : μ ≠ 0) :
    WhiteSupply.{u,w,u} γ k β H q b A hq μ ↔ WhiteSites.{u,w} γ k β H q b A hq μ :=
  ⟨fun h => white_sites_iff_trials.mpr (white_trials_of_supply h),
    fun h => white_supply_from_trials hg hm (white_sites_iff_trials.mp h)⟩

def MarkSites (j : Stable.Index) (γ k β H q b A : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ (R K₀ : ℝ) (f g : ℝ → ℝ), 0 < R → 1 ≤ K₀ →
    (∀ h, 0 < f h ∧ 0 < g h) →
    ∃ K : ℝ, K₀ ≤ K ∧ ∃ (hk : 0 < K) (D : ℝ) (L : ℝ≥0) (p₀ m₀ B₀ : ℝ),
    0 < p₀ ∧ 0 < m₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (z : Stage.{u,w} q H (k+1/2) β K A D hq hk)
        (X : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (G : PoissonAt j z),
        z.h < ε ∧ MarkExperiment z X T G γ (f z.h) (g z.h) k b R p₀ B₀ μ ∧
        Rectangle z T L m₀

theorem mark_sites_iff_trials :
    MarkSites.{u,w} j γ k β H q b A hq μ ↔ MarkTrials.{u,w} j γ k β H q b A hq μ := by
  constructor
  · intro sites R η K₀ f g hR _ hK hfg
    obtain ⟨K,big,hp,D,L,p₀,m₀,B₀,hs,hm,site⟩ := sites R K₀ f g hR hK hfg
    choose Z X T G spec using fun n : ℕ => site ((1/2:ℝ)^n) (by positivity)
    have mesh : Tendsto (fun n => (Z n).h) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
        (fun n => (Z n).hh.le) (fun n => (spec n).1.le)
    exact ⟨K,big,hp,D,Z,X,T,G,L,p₀,m₀,1,B₀,hs,hm,one_pos,mesh,
      fun n _ => (spec n).2.1,fun n _ => (spec n).2.2⟩
  · intro trial R K₀ f g hR hK hfg
    obtain ⟨K,big,hp,D,Z,X,T,G,L,p₀,m₀,σ,B₀,hs,hm,hσ,mesh,run,rect⟩ :=
      trial R 1 K₀ f g hR one_pos hK hfg
    refine ⟨K,big,hp,D,L,p₀,m₀,B₀,hs,hm,?_⟩
    intro ε hε
    obtain ⟨n,hn⟩ := (mesh.eventually (gt_mem_nhds (lt_min hε (lt_min hσ one_pos)))).exists
    have small := lt_min_iff.mp hn
    exact ⟨Z n,X n,T n,G n,small.1,run n small.2,rect n small.2⟩

theorem mark_supply_iff_sites (hg : 1/j.val ≤ γ ∧ γ < 1) (hm : μ ≠ 0) :
    MarkSupply.{u,w,u} j γ k β H q b A hq μ ↔ MarkSites.{u,w} j γ k β H q b A hq μ :=
  ⟨fun h => mark_sites_iff_trials.mpr (mark_trials_of_supply h),
    fun h => mark_supply_from_trials hg hm (mark_sites_iff_trials.mp h)⟩

end SHEUnified.PairFive.Separate
