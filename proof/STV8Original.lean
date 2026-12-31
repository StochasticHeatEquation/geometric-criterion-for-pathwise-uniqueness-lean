import STV8Entry
import DotBias6.SampleActual

/-! The deterministic estimate is used only for the unrestricted same-input
pair. A candidate map is tested on one start at a time. Common-kernel
certificates, order of the map and normalization of the tilt are proved. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {γ ρ c C q H : ℝ}

/-- The ordered-growth estimate on the physical solutions. The radius can
be any finite real. Only the stable branch uses an interval exhaustion. -/
def OrderedGrowthEstimate (α γ ρ : ℝ) : Prop :=
  RootAux.Admissible α γ → ReturnExponent.{z} α γ ρ → scaling α γ + ρ < 1 →
  ∀ c C H ε : ℝ, 0 < c → c < C → scaling α γ + 1/2 < H → 0 < ε →
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ J : ℕ in atTop, ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      (D : ClockRoot.Driver P F α) (b : Fixed α) (x y : State)
      (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (d : ℝ) (π₀ : Measure ℝ),
      b.ξ ≤ ξ₀ → (α < 2 → Icc (-r) r ⊆ b.A) →
      SchemePath D b.scheme γ x X u → SchemePath D b.scheme γ y Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w).toMeasure ≤ (X t w).toMeasure) →
      admissibleStart c C (scaling α γ) J x y d π₀ →
      let Q := Bias.law P (ratio X Y d) 2
      1 - ε ≤ Q.real (physicalTube X Y J H R)

theorem ordered_growth_of_estimate {α : ℝ} (h : OrderedGrowthEstimate.{v,z} α γ ρ) :
    OrderedGrowth.{v,z} α γ ρ := by
  intro ha hρ hstrict c C H ε hc hC hH hε
  obtain ⟨R,hR,run⟩ := h ha hρ hstrict c C H ε hc hC hH hε
  refine ⟨R,hR,?_⟩
  filter_upwards [run] with J hJ
  obtain ⟨ξ₀,r,hξ₀,est⟩ := hJ
  refine ⟨ξ₀,max r 0,hξ₀,le_max_right _ _,?_⟩
  intro Ω m P hP F hFc hFr D b x y X Y p₁ p₂ d π₀ hξ hU hX hY ho hs
  have hU' : Icc (-r) r ⊆ b.A :=
    (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)).trans hU
  refine ⟨?_,est D b x y X Y p₁ p₂ d π₀ hξ (fun _ => hU') hX hY ho hs⟩
  have pair : DotBias6.SameInput P F α γ x y X Y p₁ p₂ := by
    refine ⟨pathwise_order (b:=b) hY hX (start_order hs),?_⟩
    cases D with
    | white W => exact Or.inl ⟨rfl,W,b.scheme,hX,hY⟩
    | @marked δ N => exact Or.inr ⟨δ,rfl,N,b.ξ,b.pos,b.A,b.interval,b.bounded,b.full,hX,hY⟩
  have hp := hs.2.1
  have hd := state_gap hs.1 hs.2.2.1
  obtain ⟨_,hm,hn,_,h0,_⟩ := DotBias6.sampling_law pair hs.1 hd 2
  exact Bias.probability hm hn h0 2

/-- The previously supplied interface and the probability estimate
give exactly the same ordered-growth input. -/
theorem ordered_growth_iff_estimate {α : ℝ} :
    OrderedGrowth.{v,z} α γ ρ ↔ OrderedGrowthEstimate.{v,z} α γ ρ := by
  refine ⟨?_,ordered_growth_of_estimate⟩
  intro h ha hρ hstrict c C H ε hc hC hH hε
  obtain ⟨R,hR,run⟩ := h ha hρ hstrict c C H ε hc hC hH hε
  refine ⟨R,hR,?_⟩
  filter_upwards [run] with J hJ
  obtain ⟨ξ₀,r,hξ₀,_,est⟩ := hJ
  refine ⟨ξ₀,r,hξ₀,?_⟩
  intro Ω m P hP F hFc hFr D b x y X Y p₁ p₂ d π₀ hξ hU hX hY ho hs
  have hU' : Icc (-r) r ⊆ b.A := by
    rcases ha.upper.eq_or_lt with he|hlt
    · rw [b.full he]
      exact subset_univ _
    · exact hU hlt
  exact (est D b x y X Y p₁ p₂ d π₀ hξ hU' hX hY ho hs).2

/-- For each deterministic start the input and its image have the
ordinary law of a solution and its own noise. No pair law is imposed here. -/
def OrdinaryMap {E : Type} [MeasurableSpace E]
    (sol : Family E) (L : Measure E) (f : Reader E) : Prop :=
  Measurable f ∧ ∀ μ, Swapped sol μ (L.map fun a => (a,f (μ,a)))

theorem certify_map {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {sol : Family E} {ρ L : Measure E} {f g : Reader E} {K : Laws E}
    (hf : RepresentsFamily sol ρ K f) (hg : OrdinaryMap sol L g) :
    RepresentsFamily sol L K g := by
  have mG (μ : State) : Measurable (fun a : E => (a,g (μ,a))) :=
    measurable_id.prodMk (hg.1.comp measurable_prodMk_left)
  have mF (μ : State) : Measurable (fun a : E => (a,f (μ,a))) :=
    measurable_id.prodMk (hf.measurable.comp measurable_prodMk_left)
  have hG (μ : State) := hf.unique μ _ (hg.2 μ)
  have hF (μ : State) := hf.unique μ _ (hf.law μ)
  have he : L = ρ := by
    have e := congrArg Measure.fst ((hG 0).trans (hF 0).symm)
    unfold Measure.fst at e
    rw [Measure.map_map measurable_fst (mG 0),Measure.map_map measurable_fst (mF 0)] at e
    change L.map id = ρ.map id at e
    simpa only [Measure.map_id] using e
  have agrees (μ : State) : ∀ᵐ a ∂L, f (μ,a) = g (μ,a) := by
    have hc := hf.carries μ
    rw [← hG μ] at hc
    exact ae_of_ae_map (mG μ).aemeasurable hc
  refine ⟨hg.1,?_,hf.unique,hg.2,?_⟩
  · intro μ
    rw [← hG μ]
    have mg : Measurable (fun z : E × Cad => g (μ,z.1)) :=
      hg.1.comp (measurable_const.prodMk measurable_fst)
    exact (ae_map_iff (mG μ).aemeasurable (measurableSet_eq_fun mg measurable_snd)).mpr
      (ae_of_all _ fun _ => rfl)
  · intro μ ν h
    have ord := hf.ordered μ ν h
    rw [← he] at ord
    filter_upwards [agrees μ,agrees ν,ord] with a ha hb hc
    rwa [← ha,← hb]

def ordinaryWhite (γ : ℝ) : Branch WhiteData := fun ξ U L f =>
  U = univ ∧ ∃ hp : 0 < ξ, OrdinaryMap (WhiteLaw.{0} (whiteScheme ξ hp) γ) L f

def ordinaryMarked (a : Stable.Index) (γ : ℝ) : Branch MarkedData := fun ξ U L f =>
  ∃ (hp : 0 < ξ) (hi : OrdConnected U) (hb : Bornology.IsBounded U),
    OrdinaryMap (MarkedLaw.{0} (α:=a) (markScheme a ξ hp U hi hb) γ) L f

theorem realize_ordinary_white (ha : RootAux.Admissible 2 γ) :
    Realizes (ordinaryWhite γ) 2 γ := by
  rintro ξ U L f ⟨rfl,hp,hf⟩
  obtain ⟨_,_,_,_,_,K,hK,g,hg,_⟩ := white_shared_kernel.{0} (whiteScheme ξ hp) ha
  exact white_realizes ha ξ univ L f ⟨rfl,hp,K,hK,certify_map hg hf⟩

theorem realize_ordinary_marked (a : Stable.Index) (ha : RootAux.Admissible a.val γ) :
    Realizes (ordinaryMarked a γ) a.val γ := by
  rintro ξ U L f ⟨hp,hi,hb,hf⟩
  obtain ⟨_,_,_,_,_,K,hK,g,hg,_⟩ :=
    marked_shared_kernel.{0} a (markScheme a ξ hp U hi hb) ha
  exact marked_realizes a ha ξ U L f ⟨hp,hi,hb,K,hK,certify_map hg hf⟩

/-- Gaussian V8 success transfer conditional on the previous proposition. -/
theorem white_success_original (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} 2 γ ρ) (hstrict : scaling 2 γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling 2 γ + 1/2 < H)
    (growth : OrderedGrowthEstimate.{0,z} 2 γ ρ) :
    (∀ ξ : ℝ, 0 < ξ → ∃ (L : Measure WhiteData) (_ : IsProbabilityMeasure L)
      (f : Reader WhiteData), ordinaryWhite γ ξ univ L f ∧ WhiteRestart.{v} L f) ∧
    ConditionalBounds.{v,w} (ordinaryWhite γ) 2 γ c C H q := by
  have ha : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  refine ⟨?_,success_transfer (realize_ordinary_white ha) ha hρ hstrict hc hC hq hH
    (ordered_growth_of_estimate growth)⟩
  intro ξ hp
  obtain ⟨_,_,_,L,hl,K,hK,f,hf,hr,_⟩ := white_shared_kernel.{v} (whiteScheme ξ hp) ha
  exact ⟨L,hl,f,⟨rfl,hp,hf.measurable,hf.law⟩,hr⟩

/-- Stable V8 success transfer conditional on the previous proposition. -/
theorem marked_success_original (a : Stable.Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} a.val γ ρ) (hstrict : scaling a.val γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling a.val γ + 1/2 < H)
    (growth : OrderedGrowthEstimate.{0,z} a.val γ ρ) :
    (∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → OrdConnected U → Bornology.IsBounded U →
      ∃ (L : Measure MarkedData) (_ : IsProbabilityMeasure L)
        (f : Reader MarkedData), ordinaryMarked a γ ξ U L f ∧ MarkedRestart.{v} a L f) ∧
    ConditionalBounds.{v,w} (ordinaryMarked a γ) a.val γ c C H q := by
  have ha : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg,hg'⟩
  refine ⟨?_,success_transfer (realize_ordinary_marked a ha) ha hρ hstrict hc hC hq hH
    (ordered_growth_of_estimate growth)⟩
  intro ξ U hp hu hb
  obtain ⟨_,_,_,L,hl,K,hK,f,hf,hr,_⟩ :=
    marked_shared_kernel.{v} a (markScheme a ξ hp U hu hb) ha
  exact ⟨L,hl,f,⟨hp,hu,hb,hf.measurable,hf.law⟩,hr⟩

end DS5.Success.V8
