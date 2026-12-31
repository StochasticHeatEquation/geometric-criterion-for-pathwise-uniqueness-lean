import Unified.L15Boundary.PhysicalWeights
import Unified.L15Boundary.FirstReading

/-! On the actual pre-edit screen L09 provides the conditional gate.
Apply it to the same weights, driver and exit as the stopped pair.
No bound for the initial conditional mean is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16
open SHEUnified.BoundaryFive
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

open DS5.Gate09 (Statistics selected Screen)
open Group17.StableArray (futureArray)

variable {α γ k β c C L b h r H q ρ d A B p₀ K σ m₁ M : ℝ} {N J : ℕ}
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : State} {hh : 0 < h}


/-- The constants are uniform in the label, driver, time and realization.
The two inclusions allow null modifications of the physical cut. -/
def Gates (α γ b C σ m₁ M d A B p₀ : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ {h : ℝ}, h = b^N →
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {q H K L : ℝ} (p : Trial P F q H (power α γ+1/2) K A h)
    {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}
    {Z : ClockRoot.Driver P F α} {reg : Fixed α} {θ : Ω → Ω} {δ : Ω → State},
    SchemePath Z reg.scheme γ μ X v → Screen p X (power α γ) L b C N →
    Statistics p δ σ m₁ M →
    (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + δ z) →
    (∀ᵐ z ∂P, z ∈ selected p X θ δ Z (power α γ) d B → θ z ≠ z → z ∈ p.cut) →
    ∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] z

theorem actual_gates (ad : RootAux.Admissible α γ) (hj : α*γ < σ) (hu : σ < α)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) (hm : 0 < m₁) (hm' : 0 ≤ M) :
    ∃ d A₀ B p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < B ∧ 0 < p₀ ∧
      ∀ A ≥ A₀, Gates.{u} α γ b C σ m₁ M d A B p₀ := by
  obtain ⟨d,A₀,B,p₀,hd,hA,hB,hp,all⟩ := DS5.Gate09.uniform.{u} ad hj hu hb hb' hc hm hm'
  refine ⟨d,A₀,B,p₀,hd,hA,hB,hp,?_⟩
  intro A cap N hN h eq S ms Q ip F rc fc q H K L p μ X v Z reg θ δ sol scr stat ord
  exact (all N hN eq p (reg:=reg) cap sol scr stat ord).2

def Paired (p n : Trial P F q H k K A h) (X : Paths.Process Ω)
    (Z : ClockRoot.Driver P F α) (θ η : Ω → Ω) (δ : Ω → State) (d : ℝ) : Prop :=
  match Z with
  | .white W => EditsAt p n X (futureWhite W) θ η δ d
  | .marked D => EditsAt p n X (futureArray D) θ η δ d

def Ready (p n : Trial P F q H k K A h) (X : Paths.Process Ω)
    (Z : ClockRoot.Driver P F α) (θ : Ω → Ω) (a d p₀ : ℝ) (J : ℕ) : Prop :=
  match Z with
  | .white W => Before.{u,w} p n X θ (futureWhite W) a d p₀ J
  | .marked D => Before.{u,w} p n X θ (futureArray D) a d p₀ J

structure ExitRow (p n : Trial P F q H (power α γ+1/2) K A h) (X : Paths.Process Ω)
    (Z : ClockRoot.Driver P F α) (θ : Ω → Ω) (J : ℕ)
    (σ m₁ M d B : ℝ) : Prop where
  raw : ∃ (η : Ω → Ω) (δ : Ω → State),
    Statistics p δ σ m₁ M ∧
    (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + δ z) ∧
    (∀ᵐ z ∂P, z ∈ p.cut ↔ z ∈ selected p X θ δ Z (power α γ) d B ∧ θ z ≠ z) ∧
    Paired p n X Z θ η δ d ∧ FirstTest.{u,w} p δ J

variable {Z : ClockRoot.Driver P F α} {θ : Ω → Ω}

theorem ExitRow.killed {p n : Trial P F q H (power α γ+1/2) K A h}
    (row : ExitRow.{u,w} (γ:=γ) p n X Z θ J σ m₁ M d B) :
    ∃ Ξ : Type w, p.KilledAt Ξ := by
  obtain ⟨_,_,_,_,_,_,test⟩ := row.raw
  exact test.killed

theorem ExitRow.ready [F.IsRightContinuous] [F.IsComplete P]
    {p n : Trial P F q H (power α γ+1/2) K A h} {reg : Fixed α} {v : Paths.Field Ω}
    (row : ExitRow.{u,w} (γ:=γ) p n X Z θ J σ m₁ M d B)
    (gate : Gates.{u} α γ b C σ m₁ M d A B p₀) (hN : 1 ≤ N) (eq : h = b^N)
    (mesh : h = s J) (small : h ≤ 1/8)
    (sol : SchemePath Z reg.scheme γ μ X v)
    (screen : Screen p X (power α γ) L b C N) :
    Ready.{u,w} p n X Z θ (power α γ) d p₀ J := by
  obtain ⟨η,δ,stat,ord,cut,edit,test⟩ := row.raw
  have prob := gate N hN eq p (reg:=reg) (θ:=θ) sol screen stat ord
    (cut.mono fun _ he hs ne => he.mpr ⟨hs,ne⟩)
  have prof : ∀ᵐ z ∂P.restrict p.cut, Profile p.x (power α γ) A h (δ z) (X p.t z) := by
    filter_upwards [ae_restrict_mem (F.le p.t _ p.mc),ae_restrict_of_ae cut] with z hz he
    exact (he.mp hz).1.2.2.2.2.1
  obtain ⟨Ξ,ms,Q,ip,W,hw,mean⟩ := test.mean mesh small
  cases Z with
  | white V => exact ⟨⟨η,δ,edit,prof,Ξ,ms,Q,ip,W,hw,mean⟩,prob⟩
  | marked D => exact ⟨⟨η,δ,edit,prof,Ξ,ms,Q,ip,W,hw,mean⟩,prob⟩

omit [IsProbabilityMeasure P] in
theorem Weights.to_screen (wt : Weights P F X k β L b c C h N hh)
    (i : labels h) {p : Trial P F q H (k+1/2) K A h}
    (time : (p.t:ℝ) = i.val.1) (centre : p.x = i.val.2) (value : p.w =ᵐ[P] wt.w i) :
    Screen p X k L b C N := by
  have tm : p.t = meshT i := by rw [meshT,← time,Real.toNNReal_coe]
  filter_upwards [value] with z hz hpos
  rw [tm,centre]
  exact wt.screen i z (hz ▸ hpos)

end SHEUnified.PairFive.Separate
