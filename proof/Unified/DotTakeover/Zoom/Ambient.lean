import Unified.DotTakeover.Zoom.Restart
import Unified.DotTakeover.RegularizedBoxAmbient
import Unified.Local17.PhysicalMoment
import Unified.Theory15.UniformOrbit
import Unified.Theory01.JumpTerminal
import Unified.Theory02.WhiteTerminal

/- The power entry is the very same eight-unit event on the original
   physical kernel, transported to L02's terminal-space formulation.
   The only extra input is the terminal projection of the regularization
   limit, separately for the branch under consideration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex focus focus_meas Law full centered actualLaw)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath white_power_path marked_power_path)
open Unified.DotTakeover.RegularizedBox (WhitePowerEntry MarkedPowerEntry)
open Unified.DotTakeover.ClosedWindow (WhiteTerminalLimit MarkedTerminalLimit)
open scoped ENNReal NNReal
namespace Unified.DotTakeover.Zoom
universe v w
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

theorem rb_box (L : ℝ) : RegularizedBox.box L = Local18.box L := by
  ext ν
  change (L⁻¹ ≤ HeatStart.evolve ν 1 0 ∧ HeatStart.evolve ν 128 0 ≤ L) ↔ _
  rw [centered,centered]; rfl

theorem rb_entry (L ε : ℝ) : RegularizedBox.entry L ε = inside L ε := by
  ext ν
  change (L⁻¹ < HeatStart.evolve ν 1 0 ∧ HeatStart.evolve ν 128 0 < L-2*ε) ↔ _
  rw [centered,centered]; rfl

theorem rb_power {Q : Law} {k b L ε r : ℝ} (hb : 0 < b)
    (h : Entry Q k b L ε r) {μ : FM} (hμ : μ ∈ RegularizedBox.box (2*L))
    {R : ProbabilityMeasure FM} (e : R.toMeasure = Q (1-b).toNNReal μ) :
    ENNReal.ofReal (8*b^r) ≤ R.toMeasure (RegularizedBox.entryAt b k L ε) := by
  rw [rb_box] at hμ
  have g := h μ hμ
  have eq : focus b k 0 ⁻¹' inside L ε = RegularizedBox.entryAt b k L ε := by
    rw [← rb_entry]
    exact Set.ext fun ν => (RegularizedBox.entry_zoom b k L ε hb ν).symm
  rw [Measure.real,full,Kernel.map_apply _ (focus_meas _ _ _),← e,
    Measure.map_apply (focus_meas _ _ _) (inside_meas _ _),eq] at g
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr g

theorem white_entry {γ b L ε r : ℝ} {hg : 1/2 ≤ γ ∧ γ < 1} (hb : 0 < b)
    (h : Entry (Shift.whiteKernel.{w} hg) (powerIndex 2 γ) b L ε r) :
    WhitePowerEntry γ b (powerIndex 2 γ) L ε r := by
  rintro μ hμ R ⟨S,W,X,u,sol,rfl⟩
  have weak := white_power_path sol
  have law := Theory02.WhiteTerminal.whiteStart weak (SHEClosed.Actual.Regularity.gaussian_paths weak)
  apply rb_power hb h hμ
  rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,
    Theory15.white_universe.{w,0} hg]
  exact Shift.white_from_state law _

theorem marked_entry {δ : Stable.Index} {γ b L ε r : ℝ} {hg : 1/δ.val ≤ γ ∧ γ < 1}
    (hb : 0 < b)
    (h : Entry (Shift.jumpKernel.{w} (b:=δ) hg) (powerIndex δ.val γ) b L ε r) :
    MarkedPowerEntry δ γ b (powerIndex δ.val γ) L ε r := by
  rintro μ hμ R ⟨S,D,X,u,sol,rfl⟩
  have weak := marked_power_path sol
  have law := Theory01.JumpTerminal.start weak (SHEClosed.Actual.Regularity.stable_paths weak)
  apply rb_power hb h hμ
  rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,
    Theory15.jump_universe.{w,0} (b:=δ) hg]
  exact Shift.jump_from_state law _

section
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {α γ : ℝ}
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem as_white (d : ClockRoot.Driver P F α) (B : Fixed 2) (e : α = 2)
    (sol : SchemePath d (e.symm ▸ B : Fixed α).scheme γ μ X u) :
    ∃ W : WhiteNoise P F, WhitePath W B.scheme γ μ X u := by
  cases d with
  | white W => exact ⟨W,sol⟩
  | marked J =>
    rename_i δ
    exact (δ.property.2.ne e).elim

theorem as_marked {δ : Stable.Index} (d : ClockRoot.Driver P F α) (B : Fixed δ.val)
    (e : α = δ.val) (sol : SchemePath d (e.symm ▸ B : Fixed α).scheme γ μ X u) :
    ∃ D : Stable.MarkedPRM δ P F, MarkedPath D B.scheme γ μ X u := by
  cases d with
  | white W => exact (δ.property.2.ne e.symm).elim
  | marked J =>
    rename_i η
    have h : η = δ := Subtype.ext e
    subst η
    exact ⟨J,sol⟩
end

def TerminalLimits (α γ : ℝ) : Prop :=
  (α = 2 → ∀ b ∈ Ioo (0:ℝ) 1, WhiteTerminalLimit γ (1-b).toNNReal) ∧
  (∀ δ : Stable.Index, α = δ.val → ∀ b ∈ Ioo (0:ℝ) 1, MarkedTerminalLimit δ γ (1-b).toNNReal)

theorem ambient_of_limit {Q : Law} {α γ r : ℝ} (law : actualLaw.{w} Q α γ)
    (ha : RootAux.Admissible α γ) (hr : 0 < r) (limit : TerminalLimits α γ) :
    AmbientBox.{v} Q α γ r := by
  rcases law with ⟨hg,rfl,rfl,_⟩ | ⟨δ,hg,rfl,rfl,_⟩
  · unfold AmbientBox
    intro k b L ε hb hl he e
    obtain ⟨ξ,hξ,ret⟩ := RegularizedBox.white_box_return_ambient ha hb hr hl he
      (white_entry.{w} (hg:=hg) hb.1 e) (limit.1 rfl b hb)
    refine ⟨ξ,1,hξ,one_pos,?_⟩
    intro B sm _ ν hν Ω m P ip F fr fc d X u sol
    obtain ⟨W,path⟩ := as_white d B rfl sol
    rw [← rb_box] at hν
    rw [← rb_box]
    exact ret B sm ν hν P path
  · unfold AmbientBox
    intro k b L ε hb hl he e
    obtain ⟨ξ,R,hξ,hR,ret⟩ := RegularizedBox.marked_box_return_ambient δ ha hb hr hl he
      (marked_entry.{w} (δ:=δ) (hg:=hg) hb.1 e) (limit.2 δ rfl b hb)
    refine ⟨ξ,R,hξ,hR,?_⟩
    intro B sm large ν hν Ω m P ip F fr fc d X u sol
    obtain ⟨J,path⟩ := as_marked (δ:=δ) d B rfl sol
    rw [← rb_box] at hν
    rw [← rb_box]
    exact ret B sm large ν hν P path

theorem box_at_of_limit {Q : Law} {α γ r : ℝ} (law : actualLaw.{w} Q α γ)
    (ha : RootAux.Admissible α γ) (hr : 0 < r) (limit : TerminalLimits α γ) :
    BoxAt.{v} Q α γ r :=
  box_at_of_ambient ha (ambient_of_limit law ha hr limit)

end Unified.DotTakeover.Zoom
