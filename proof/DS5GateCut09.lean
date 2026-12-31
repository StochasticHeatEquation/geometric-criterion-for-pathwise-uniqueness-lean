import DS5GateFullWhite09
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open G23.JointLaw (WhiteLaw MarkedLaw whiteRecord MarkedData)
open Group17.StableArray (fullArray)
open DotCM.Mix (restore supportedBox outputBound)
open DS5.Box DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv BoundedContinuousFunction Classical
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 6400000
universe u
variable {L γ q b C : ℝ}


open Unified.Couple (whiteCode whiteRect)
open Unified.DotTakeover.Zoom (flag)
open SHEUnified.Group19.Killed (Transport)
open DotCM.Mix (physical)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {h Q H a K A d K₀ p₀ k : ℝ} {X : Paths.Process Ω}
  {p : Trial P F Q H a K A h} {E : Set Ω} {θ : Ω → Ω}

def R14Shift (p : Trial P F Q H a K A h) (W : WhiteNoise P F) (E : Set Ω)
    (θ : Ω → Ω) : Prop :=
  ∀ j, let B := DS5.Grid.box ((p.t:ℝ)-h) p.x h
       ∀ᵐ z ∂P.restrict E, whiteCode W (θ z) j = whiteCode W z j +
         volume.real ((whiteRect j).carrier ∩ B) / Real.sqrt (volume.real B)

theorem shift_record (W : WhiteNoise P F) (hh : 0 < h) (hu : h ≤ 1)
    (sh : R14Shift p W E θ) :
    ∀ᵐ z ∂P.restrict E, whiteRecord W (θ z) =
      DotCM.Mix.edit (physical (p.t-h.toNNReal) h.toNNReal p.x) (whiteRecord W z) := by
  filter_upwards [ae_all_iff.mpr sh] with z hz
  rw [DotCM.Mix.edit_input]
  funext i
  rw [← DS5.Accepted.original,DS5.Accepted.encode,DotCM.translatedCode,trial_box p hh hu]
  exact congrArg (Real.sqrt 2 * ·) (hz _)

def WhiteGate (p : Trial P F Q H a K A h) (X : Paths.Process Ω) (W : WhiteNoise P F)
    (k d K₀ p₀ : ℝ) : Prop :=
  ∃ (Δ : Ω → State) (E : Set Ω), Measurable[F p.t] Δ ∧ MeasurableSet[F p.t] E ∧
    (∀ᵐ z ∂P, z ∈ E → z ∈ eligible p X Δ (.white W) k d K₀) ∧
    (∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[Unified.DotTakeover.Zoom.flag E | F (p.t-h.toNNReal)] z) ∧
    (∀ {Q' H' a' K' A' : ℝ} (n : Trial P F Q' H' a' K' A' h), n.t = p.t →
       (∀ᵐ z ∂P, 0 < n.w z → 0 < p.w z) → (∀ᵐ z ∂P, z ∈ E → z ∈ n.cut) →
         ∀ᵐ z ∂P, 0 < n.w z → p₀ ≤ P[n.gate | F (n.t-h.toNNReal)] z) ∧
    ∀ {S : Set Ω} {θ : Ω → Ω}, Transport P S θ → R14Shift p W S θ →
      ∀ᵐ z ∂P.restrict S, z ∈ E → z ∈ selected p X θ Δ (.white W) k d K₀ ∧ θ z ≠ z

theorem white_start (hL : 0 < L)
    (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1) (hj : 2*γ < q) (hq : q < 2)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ d A₀ K₀ p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A : ℝ} (p : Trial P F Q H (powerIndex 2 γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
      (W₀ : WhiteNoise P F) (reg : Fixed 2),
      A₀ ≤ A → SchemePath (.white W₀) reg.scheme γ μ X x →
      Screen p X (powerIndex 2 γ) L b C N →
      Room reg (ξ₀ * h^(powerIndex 2 γ)) 1 →
      WhiteGate p X W₀ (powerIndex 2 γ) d K₀ p₀ := by
  obtain ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,w⟩ := physical_white.{u} hL hγ hγ' hj hq hb hb' hc
  refine ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,?_⟩
  intro N hN h he Ω m P pr F rc fc Q H K A p μ X x W₀ reg cap sol screen room
  have hh : 0 < h := he.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := he.trans_le (pow_le_one₀ hb.le hb'.le)
  obtain ⟨Δ,md,⟨E,me,sel,prob⟩,ident⟩ := w N hN he p W₀ reg cap sol screen room
  refine ⟨Δ,E,md,me,sel,prob,?_,?_⟩
  · intro Q' H' a' K' A' n time pos trim
    exact gate_trim (p:=p) me prob n time pos trim
  intro S θ map sh
  obtain ⟨_,_,_,_,f₀,rep₀⟩ := choose_reader reg ⟨hγ,hγ'⟩
  filter_upwards [map.pull (white_original (W:=W₀) (b:=reg) sol rep₀).2,
    shift_record W₀ hh hu sh,ae_restrict_of_ae (ident rep₀),ae_restrict_of_ae sel]
    with z hz heq hy he' hm
  have h₀ := he' hm
  have eq : X p.t (θ z) = X p.t z + Δ z := by
    rw [← hz p.t,heq]
    exact hy h₀.1
  have hs : z ∈ selected p X θ Δ (.white W₀) (powerIndex 2 γ) d K₀ :=
    ⟨h₀.1,eq,h₀.2⟩
  exact ⟨hs,changed hd hh hs⟩

#print axioms shift_record
#print axioms white_start
end DS5.Gate09
