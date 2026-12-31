import Unified.L15Boundary.CanonicalScale
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Ordered DS5.Gate09
open G23.JointLaw (Space)
open DotCM.Canon
namespace SHEUnified.PairFive.Separate.Canonical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
  Space.m Space.prob Space.complete Space.rc
universe w t
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 650
variable {k β L b c C h q H K A d p₀ ξ ξ₀ R γ : ℝ}
  {N J j : ℕ} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {hA : 0 < A}
  {μ : State}

open Unified.Local17.Physical (powerIndex)
open Unified.Couple (whiteCode whiteRect)
open SHEUnified.BoundaryFive
open SHEUnified.DC30

/-- L09 canonical_white at both universes zero. The two definitions
physicalT and R14Shift are expanded to avoid a second copy of their API. -/
def R22 (γ L b C : ℝ) : Prop :=
    ∃ ξ₀ d A₀ K₀ p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      (W : WhiteNoise P F) {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
      {Q H K A : ℝ} (p : Trial (law W ν) (history W ν) Q H (powerIndex 2 γ + 1/2) K A h)
      {μ : State} {X : Paths.Process (Sample W ν)} {x : Paths.Field (Sample W ν)} (reg : Fixed 2),
      A₀ ≤ A → SchemePath (.white (driver W ν)) reg.scheme γ μ X x →
      Screen p X (powerIndex 2 γ) L b C N →
      Room reg (ξ₀ * h^(powerIndex 2 γ)) 1 →
      let θ := plusMap W ν p
      (∀ S : Set (Sample W ν), ∀ j, let B := DS5.Grid.box ((p.t:ℝ)-h) p.x h
        ∀ᵐ z ∂(law W ν).restrict S, whiteCode (driver W ν) (θ z) j = whiteCode (driver W ν) z j +
          volume.real ((whiteRect j).carrier ∩ B) / Real.sqrt (volume.real B)) ∧
      ∃ Δ : Sample W ν → State, Measurable[history W ν p.t] Δ ∧
        (∀ᵐ z ∂law W ν, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) ∧
        Ticket p X θ Δ (.white (driver W ν)) (powerIndex 2 γ) d K₀ p₀

def WhiteInput (γ : ℝ) : Prop :=
  ∀ {L q b C : ℝ}, 0 < L → 1/(2:ℝ) ≤ γ → γ < 1 → 2*γ < q → q < 2 →
    0 < b → b < 1 → 0 < C → R22 γ L b C

theorem project (input : WhiteInput γ) (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hL : 0 < L) (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ d A₀ R p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < R ∧ 0 < p₀ ∧
      ∀ A ≥ A₀, Gate γ L b C ξ₀ d A R p₀ := by
  obtain ⟨ξ₀,d,A₀,R,p₀,hξ,hd,hA,hR,hp,go⟩ :=
    input (q:=γ+1) hL hg.1 hg.2 (by linarith [hg.2]) (by linarith [hg.2]) hb hb' hc
  refine ⟨ξ₀,d,A₀,R,p₀,hξ,hd,hA,hR,hp,?_⟩
  intro A cap N hN h V W q H K p μ X x reg sol screen room
  exact (go N hN rfl W pointLaw p reg cap sol screen room).2

def Late (γ β L c C ξ₀ d A R p₀ q H : ℝ) (hq : 2 < q) (hA : 0 < A)
    (μ : State) (j : ℕ) : Prop :=
  ∀ K₀ : ℝ, 1 ≤ K₀ → ∃ K ≥ K₀, ∃ hk : 0 < K, ∃ᶠ N in atTop,
    Post.{w} γ β L (s j) c C ξ₀ d A R p₀ q H K hq hk hA μ N (j*N)

theorem from_late (ok : RootAux.Admissible 2 γ)
    (weights : UniformWeights.{0} 2 γ β L (s j) c C μ) (hb : s j < 1)
    (hc : 0 < c) (h₀ : 0 < ξ₀) (hp : 0 < p₀)
    (gate : Gate γ L (s j) C ξ₀ d A R p₀)
    (late : Late.{w} γ β L c C ξ₀ d A R p₀ q H hq hA μ j) :
    WhiteSites.{0,w} γ (power 2 γ) β H q d A hq μ := by
  intro U K₀ f g _ hK pos
  obtain ⟨K,le,hk,many⟩ := late K₀ hK
  refine ⟨K,le,hk,C,densityCap R,p₀,c,hp,hc,?_⟩
  intro ε he
  have lim : Tendsto (fun n : ℕ => (s j)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (s_pos j).le hb
  have even := (eventually_ge_atTop (1:ℕ)).and
    (lim.eventually (gt_mem_nhds (lt_min he (by norm_num : (0:ℝ) < 1/8))))
  obtain ⟨N,post,hn,small⟩ := (many.and_eventually even).exists
  obtain ⟨z,X,T,G,mesh,run,rect⟩ := at_scale ok weights (s_pos j) hn (exact_mesh j N)
    (lt_min_iff.mp small).2.le (pos ((s j)^N)).1 h₀ gate post U (g ((s j)^N))
  exact ⟨z,X,T,G,mesh.trans_lt (lt_min_iff.mp small).1,by rw [mesh]; exact run,rect⟩

def WhiteStopped (γ β H q : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ L₀ : ℝ, 0 < L₀ → ∃ L ≥ L₀, ∀ (j : ℕ) (c C : ℝ), 0 < j → s j < 1 →
    0 < c → 0 < C → UniformWeights.{0} 2 γ β L (s j) c C μ →
    ∀ ξ₀ d A₀ R p₀ : ℝ, 0 < ξ₀ → 0 < d → 0 < A₀ → 0 < R → 0 < p₀ →
    (∀ A ≥ A₀, Gate γ L (s j) C ξ₀ d A R p₀) →
    ∃ A ≥ A₀, ∃ hA : 0 < A, Late.{w} γ β L c C ξ₀ d A R p₀ q H hq hA μ j

theorem white_finite {r : ℝ} (ha : 1 < (2:ℝ) ∧ (2:ℝ) ≤ 2) (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hm : μ ≠ 0) (params : Schedule (power 2 γ) (rhoOf ha hg) r β H q)
    (input : WhiteInput γ) (gain : UnitGain.{0} 2 γ)
    (fill : WhiteStopped.{w} γ β H q params.qlarge μ) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ PhysicalGrowth WhiteEstimate γ d A (power 2 γ) H ∧
      WhiteSites.{0,w} γ (power 2 γ) β H q d A params.qlarge μ := by
  obtain ⟨L₀,hL₀,chooseL⟩ := selected_weights.{0} ha hg hm params
  obtain ⟨L,le,make⟩ := fill L₀ hL₀
  obtain ⟨j,hj,hb,c,C,hc,hC,weights⟩ := chooseL L le
  obtain ⟨ξ₀,d,A₀,R,p₀,h₀,hd,hA,hR,hp,gate⟩ :=
    project input hg (hL₀.trans_le le) (s_pos j) hb hC
  obtain ⟨A,cap,pos,late⟩ :=
    make j c C hj hb hc hC weights ξ₀ d A₀ R p₀ h₀ hd hA hR hp gate
  refine ⟨d,A,hd,pos,(physical_growth_of_gain ha hg params gain hd pos).1 rfl,?_⟩
  exact from_late ⟨ha.1,ha.2,hg.1,hg.2⟩ weights hb hc h₀ hp (gate A cap) late

end SHEUnified.PairFive.Separate.Canonical

