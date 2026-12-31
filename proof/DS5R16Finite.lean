import DS5R16Scale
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
namespace DS5.RealRows
set_option maxHeartbeats 4400000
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

open SHEUnified.Group12
open Unified.Local17

/-- Only one original mesh at a time. Uniform constants precede the scale
    and regularisation choices. No limit law or expected mass premise. -/
def WhiteFinite (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent 2 γ
  let a := k+1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
      ∀ L₀ : ℝ, 0 < L₀ → ∃ L ≥ L₀, ∀ I₀ : ℕ, 3 ≤ I₀ → ∃ I ≥ I₀,
      ∀ C : ℝ, 0 < C → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ (K : ℝ) (hk : 0 < K) (L' : ℝ≥0) (p₀ : ℝ), K₀ ≤ K ∧ 0 < p₀ ∧
        ∀ n : ℕ, ∃ N ≥ n+1, ∀ ξ r : ℝ, 0 < ξ → 0 < r →
          WhiteScale.{u} γ μ q H β K A L (s I) C b p₀ hq hk L' N (I*N) ξ r

theorem white_meshes {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (ad : RootAux.Admissible 2 γ) (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hμ : μ ≠ 0) (finite : WhiteFinite.{u} γ ρ μ) :
    WhiteMeshes.{u,0} γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ
  let k := growthHeightExponent 2 γ
  have prices : Prices.{u} 2 γ β μ := literal_prices witness ad hr hu hlo hhi hμ
  obtain ⟨L₀,hL,paid⟩ := paid_scales ad.upper prices
  obtain ⟨L,large,refineI⟩ := finite r β q H hr hu hlo hhi hq hH hβ L₀ hL
  obtain ⟨I₀,hI,price⟩ := paid L large
  obtain ⟨I,big,step⟩ := refineI I₀ hI
  obtain ⟨c,C,hc,hC,levels⟩ := price I big
  obtain ⟨b,A,hb,hA,draw⟩ := step C hC
  refine ⟨b,A,hb,hA,?_⟩
  intro R η K₀ f g hR hη hK pos
  obtain ⟨K,hk,L',p₀,le,hp,scales⟩ := draw K₀ hK
  choose N bound realize using scales
  have one (n : ℕ) :
      ∃ (z : Stage.{u,0} q H (k+1/2) β K A C hq hk) (Y : Paths.Process z.Ω)
        (T : labels z.h → z.Ω → z.Ω) (W : GaussianAt z), z.h = s I ^ N n ∧
        WhiteExperiment z Y T W γ (f z.h) (g z.h) k b R p₀ μ ∧ Rectangle z T L' c := by
    have hn : 1 ≤ N n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (bound n)
    obtain ⟨_,clock,small⟩ := mesh_clock (hI.trans big) (N n) hn
    obtain ⟨ξ',r',hξ,less,more,fee⟩ :=
      levels (N n) hn _ _ (pos (s I ^ N n)).1 (pos (s I ^ N n)).2
    obtain ⟨z,X,T,W,eq,trial,rect⟩ :=
      white_experiment ad clock small less more fee
        (realize n ξ' r' hξ ((pos _).2.trans_le more)) R
    exact ⟨z,X,T,W,eq,by simpa only [eq] using trial,rect⟩
  choose Z X T W eq run rect using one
  refine ⟨K,C,hk,Z,X,T,W,L',p₀,c,1,le,hp,hc,one_pos,?_,fun n _ => run n,
    fun n _ => rect n⟩
  have seq : Tendsto N atTop atTop :=
    tendsto_atTop_mono bound (tendsto_add_atTop_nat 1)
  have lt : s I < 1 := (s_anti (hI.trans big)).trans_lt (by norm_num [s])
  simp_rw [eq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (s_pos _).le lt).comp seq

#print axioms white_meshes

/-- Only one original mesh at a time. Uniform constants precede the scale
    and regularisation choices. No limit law or expected mass premise. -/
def MarkedFinite (j : Stable.Index) (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent j.val γ
  let a := k+1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
      ∀ L₀ : ℝ, 0 < L₀ → ∃ L ≥ L₀, ∀ I₀ : ℕ, 3 ≤ I₀ → ∃ I ≥ I₀,
      ∀ C : ℝ, 0 < C → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ (K : ℝ) (hk : 0 < K) (L' : ℝ≥0) (p₀ B₀ : ℝ), K₀ ≤ K ∧ 0 < p₀ ∧
        ∀ n : ℕ, ∃ N ≥ n+1, ∀ ξ r : ℝ, 0 < ξ → 0 < r →
          MarkedScale.{u} j γ μ q H β K A L (s I) C b p₀ B₀ hq hk L' N (I*N) ξ r

theorem marked_meshes {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (ad : RootAux.Admissible j.val γ) (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hμ : μ ≠ 0) (finite : MarkedFinite.{u} j γ ρ μ) :
    MarkedMeshes.{u,0} j γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ
  let k := growthHeightExponent j.val γ
  have prices : Prices.{u} j.val γ β μ := literal_prices witness ad hr hu hlo hhi hμ
  obtain ⟨L₀,hL,paid⟩ := paid_scales ad.upper prices
  obtain ⟨L,large,refineI⟩ := finite r β q H hr hu hlo hhi hq hH hβ L₀ hL
  obtain ⟨I₀,hI,price⟩ := paid L large
  obtain ⟨I,big,step⟩ := refineI I₀ hI
  obtain ⟨c,C,hc,hC,levels⟩ := price I big
  obtain ⟨b,A,hb,hA,draw⟩ := step C hC
  refine ⟨b,A,hb,hA,?_⟩
  intro R η K₀ f g hR hη hK pos
  obtain ⟨K,hk,L',p₀,B₀,le,hp,scales⟩ := draw K₀ hK
  choose N bound realize using scales
  have one (n : ℕ) :
      ∃ (z : Stage.{u,0} q H (k+1/2) β K A C hq hk) (Y : Paths.Process z.Ω)
        (T : labels z.h → z.Ω → z.Ω) (W : PoissonAt j z), z.h = s I ^ N n ∧
        MarkExperiment z Y T W γ (f z.h) (g z.h) k b R p₀ B₀ μ ∧ Rectangle z T L' c := by
    have hn : 1 ≤ N n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (bound n)
    obtain ⟨_,clock,small⟩ := mesh_clock (hI.trans big) (N n) hn
    obtain ⟨ξ',r',hξ,less,more,fee⟩ :=
      levels (N n) hn _ _ (pos (s I ^ N n)).1 (pos (s I ^ N n)).2
    obtain ⟨z,X,T,W,eq,trial,rect⟩ :=
      marked_experiment ad clock small less more fee
        (realize n ξ' r' hξ ((pos _).2.trans_le more)) R
    exact ⟨z,X,T,W,eq,by simpa only [eq] using trial,rect⟩
  choose Z X T W eq run rect using one
  refine ⟨K,C,hk,Z,X,T,W,L',p₀,c,1,B₀,le,hp,hc,one_pos,?_,fun n _ => run n,
    fun n _ => rect n⟩
  have seq : Tendsto N atTop atTop :=
    tendsto_atTop_mono bound (tendsto_add_atTop_nat 1)
  have lt : s I < 1 := (s_anti (hI.trans big)).trans_lt (by norm_num [s])
  simp_rw [eq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (s_pos _).le lt).comp seq

#print axioms marked_meshes

end DS5.RealRows
