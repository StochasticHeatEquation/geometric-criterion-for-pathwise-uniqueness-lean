import DS5SuccessTransfer
import Unified.Local16.StrongSharedKernel

/-! The only external estimate in this reduction is deterministic ordered
    growth at tolerance 1/4. The input laws are the B106 strong families.
    The thresholds are chosen before all probability spaces and starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified Unified.Stable SheTheorem
open Unified.Local16
open SHEClosed.Conditional (Scheme)
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success
set_option maxHeartbeats 1300000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe v w

abbrev Branch (E : Type) [MeasurableSpace E] := ℝ → Set ℝ → Measure E → Reader E → Prop

def whiteScheme (ξ : ℝ) (hp : 0 < ξ) : Regular 2 :=
  ⟨.regularized ξ hp univ ordConnected_univ (fun h => False.elim (lt_irrefl _ h)) (fun _ => rfl),
    by intro h; cases h⟩

def markScheme (a : Index) (ξ : ℝ) (hp : 0 < ξ) (A : Set ℝ) (ha : OrdConnected A)
    (hb : Bornology.IsBounded A) : Regular a.val :=
  ⟨.regularized ξ hp A ha (fun _ => hb) (fun h => False.elim (a.property.2.ne h)),
    by intro h; cases h⟩

def whiteMaps (γ : ℝ) : Branch WhiteData := fun ξ A ρ f =>
  A = univ ∧ ∃ (hp : 0 < ξ) (L : Laws WhiteData) (_ : IsMarkovKernel L),
    RepresentsFamily (WhiteLaw.{0} (whiteScheme ξ hp) γ) ρ L f

def markMaps (a : Index) (γ : ℝ) : Branch MarkedData := fun ξ A ρ f =>
  ∃ (hp : 0 < ξ) (ha : OrdConnected A) (hb : Bornology.IsBounded A)
    (L : Laws MarkedData) (_ : IsMarkovKernel L),
    RepresentsFamily (MarkedLaw.{0} (α:=a) (markScheme a ξ hp A ha hb) γ) ρ L f

def admissibleStart (c C k : ℝ) (J : ℕ) (x y : State) (b : ℝ) (π₀ : Measure ℝ) : Prop :=
  0 < b ∧ IsProbabilityMeasure π₀ ∧
  x.toMeasure = y.toMeasure + ENNReal.ofReal b • π₀ ∧
  c * (s J)^(k+1/2) ≤ b ∧ b ≤ C * (s J)^(k+1/2) ∧
  Integrable (fun z => z^4) π₀ ∧ (∫ z, z^4 ∂π₀) ≤ C * (s J)^2 ∧
  ∀ l ∈ Icc (s J) 1, (∫ z, heatKernel (100*l) (0-z) ∂y.toMeasure) ≤ C*l^k

variable {E : Type} [MeasurableSpace E]
  {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ξ → ℝ} {q c C k H : ℝ}

/-- Ordered growth at tolerance 1/4 on deterministic canonical starts. -/
def Growth (D : Branch E) (c C k H : ℝ) : Prop :=
  ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ J : ℕ, s J ≤ η →
    ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧ 0 < r ∧
      ∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → ξ ≤ ξ₀ → Icc (-r) r ⊆ U →
      ∀ (ρ : Measure E) (f : Reader E), D ξ U ρ f →
      ∀ (x y : State) (b : ℝ) (π₀ : Measure ℝ),
      admissibleStart c C k J x y b π₀ → BiasedTube ρ f x y b J H R

/-- Uniform success bounds, with the deterministic killed-mean assumption
    used only at the requested u. The event is over the entire closed interval. -/
def UniformSuccess (D : Branch E) (W : ℝ≥0 → Ξ → ℝ) (Q : Measure Ξ)
    (c C k H q : ℝ) : Prop :=
  ∃ c₁ C₁ c₂ C₂ K₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∃ η : ℝ, 0 < η ∧ ∀ J : ℕ, s J ≤ η →
    ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧ 0 < r ∧
    ∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → ξ ≤ ξ₀ → Icc (-r) r ⊆ U →
    ∀ (ρ : Measure E) (f : Reader E), D ξ U ρ f →
    ∀ u : Clock, (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration Clock m} [F.IsComplete P],
    ∀ (X Y : Ω → State) (A : Set Ω) (law : Ω → Measure ℝ) (Z : Ω → Pair) (B : Clock → Ω → ℝ),
    let M := massPair Z
    Measurable Z → Martingale M F P → Supermartingale B F P →
    clockRC P B → 0 ≤ᵐ[P] M endTime → 0 ≤ᵐ[P] B u → B u ≤ᵐ[P] M u →
    StartMean P F M B A law W Q J u K q C →
    PairLaw P (held F) Z A ρ f X Y →
    (∀ᵐ ω ∂P, ω ∈ A → admissibleStart c C k J (X ω) (Y ω) (M startTime ω) (law ω)) →
    let S := clockTube B M (fun t => c₁ * (s J + t)^H) C₁ u
    MeasurableSet[F u] S ∧ ∀ᵐ ω ∂P,
      c₂ * M startTime ω ≤ P[S.indicator (fun _ => (1:ℝ)) | F startTime] ω ∧
      P[S.indicator (fun _ => (1:ℝ)) | F startTime] ω ≤ C₂ * M startTime ω

theorem uniform_success (D : Branch E) (hW : IsBrownianReal W Q)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : 0 ≤ H)
    (hg : Growth D (c/2) C k H) :
    UniformSuccess.{v,w} D W Q c C k H q := by
  obtain ⟨R,η,hR,hη,g⟩ := hg
  obtain ⟨K₀,hK₀,h⟩ := success_transfer.{v,w} hW hq (hc.le.trans hC) hH hR
  have ht := terminal_pos H hR
  refine ⟨R⁻¹/2,R,R⁻¹/2,(terminalFloor H R)⁻¹,K₀,by positivity,hR,by positivity,
    inv_pos.mpr ht,hK₀,?_⟩
  intro K hK
  refine ⟨min η (1/4),lt_min hη (by norm_num),?_⟩
  intro J hJ
  obtain ⟨hη',hJ'⟩ := le_min_iff.mp hJ
  obtain ⟨ξ₀,r,hξ₀,hr,gg⟩ := g J hη'
  refine ⟨ξ₀,r,hξ₀,hr,?_⟩
  intro ξ U hp hξ hu ρ f hd u hu₁ hu₂ Ω m P iP F iF X Y A law Z B M mz hM hB rc nm nb dom hs hl ho
  have bias : ∀ᵐ ω ∂P, ω ∈ A → 0 < M startTime ω ∧
      BiasedTube ρ f (X ω) (Y ω) (M startTime ω) J H R := by
    filter_upwards [ho] with ω hw
    intro hA
    obtain ⟨pos,prob,eq,low,hi⟩ := hw hA
    exact ⟨pos,gg ξ U hp hξ hu ρ f hd _ _ _ (law ω)
      ⟨pos,prob,eq,(mul_le_mul_of_nonneg_right (half_le_self hc.le)
        (Real.rpow_nonneg (s_pos J).le _)).trans low,hi⟩⟩
  have res := h K hK J hJ' u hu₁ hu₂ ρ f X Y A law Z B mz hM hB rc nm nb dom hs hl bias
  have e : (fun t : ℝ => R⁻¹/2 * (s J + t)^H) = fun t => R⁻¹ * (s J + t)^H / 2 := by
    funext t
    ring
  dsimp only
  rw [e]
  refine ⟨res.1,?_⟩
  filter_upwards [res.2] with ω hw
  exact ⟨(show R⁻¹/2 * M startTime ω = M startTime ω / 2 / R by ring).trans_le hw.1,
    hw.2.trans_eq (show M startTime ω / terminalFloor H R =
      (terminalFloor H R)⁻¹ * M startTime ω by ring)⟩

theorem success_white (γ : ℝ) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hW : IsBrownianReal W Q) (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : 0 ≤ H)
    (growth : Growth (whiteMaps γ) (c/2) C k H) :
    (∀ ξ : ℝ, 0 < ξ → ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (f : Reader WhiteData), whiteMaps γ ξ univ ρ f ∧ WhiteRestart.{v} ρ f) ∧
    UniformSuccess.{v,w} (whiteMaps γ) W Q c C k H q := by
  refine ⟨?_,uniform_success _ hW hc hC hq hH growth⟩
  intro ξ hp
  have ha : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨_,_,_,ρ,hρ,L,hL,f,hf,hr,_⟩ := white_shared_kernel.{v} (whiteScheme ξ hp) ha
  exact ⟨ρ,hρ,f,⟨rfl,hp,L,hL,hf⟩,hr⟩

theorem success_marked (a : Index) (γ : ℝ) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hW : IsBrownianReal W Q) (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : 0 ≤ H)
    (growth : Growth (markMaps a γ) (c/2) C k H) :
    (∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → OrdConnected U → Bornology.IsBounded U →
      ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
        (f : Reader MarkedData), markMaps a γ ξ U ρ f ∧ MarkedRestart.{v} a ρ f) ∧
    UniformSuccess.{v,w} (markMaps a γ) W Q c C k H q := by
  refine ⟨?_,uniform_success _ hW hc hC hq hH growth⟩
  intro ξ U hp hu hb
  have ha : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg,hg'⟩
  obtain ⟨_,_,_,ρ,hρ,L,hL,f,hf,hr,_⟩ :=
    marked_shared_kernel.{v} a (markScheme a ξ hp U hu hb) ha
  exact ⟨ρ,hρ,f,⟨hp,hu,hb,L,hL,hf⟩,hr⟩

#print axioms success_white
#print axioms success_marked
#print axioms uniform_success
end DS5.Success
