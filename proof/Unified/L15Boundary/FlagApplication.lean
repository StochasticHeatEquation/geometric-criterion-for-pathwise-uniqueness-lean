import Unified.L15Boundary.TwoRestarts

/-! Convert the physical-time flag on the L26 input to exactly the
indicator in the two moment sums. Its full mass pullback follows from
the inverse identity, simultaneously at every deterministic time. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
open SHEUnified.Group19.Killed (FixedPull flag success)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b c C c₂ C₂ : ℝ}
    {μ : State} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {ρ : Measure E} {N : ℝ≥0 → Ω → E} {f : Reader E}

theorem flag_eq_hit (d : Trial P F q H a K A h) (c C : ℝ) :
    flag d.cut d.mass d.M d.t 2 (fun r => c * (h + r - d.t)^H) (fun _ => C) =
      d.hit c C := by
  have ev : success d.cut d.mass d.M d.t 2 (fun r => c * (h + r - d.t)^H)
      (fun _ => C) = d.success c C := by
    ext w
    constructor
    · rintro ⟨hw,all⟩
      refine ⟨hw,fun v hv => ?_⟩
      have inside : v+d.t ∈ Icc d.t (2:ℝ≥0) :=
        ⟨le_add_self,(le_tsub_iff_right d.time).mp hv⟩
      have z := all (v+d.t) inside
      dsimp only at z
      rw [NNReal.coe_add,← add_assoc,add_sub_cancel_right] at z
      exact z
    · rintro ⟨hw,all⟩
      refine ⟨hw,fun r hr => ?_⟩
      have z := all (r-d.t) (tsub_le_tsub_right hr.2 d.t)
      rw [tsub_add_cancel_of_le hr.1,NNReal.coe_sub hr.1,← add_sub_assoc] at z
      exact z
  unfold flag Trial.hit
  rw [ev]

theorem hit_pullback (time : n.t = p.t) (θ : Ω → Ω)
    (pull : ∀ᵐ w ∂P.restrict p.cut, ∀ f g : ℝ≥0 → ℝ,
      flag n.cut n.mass n.M p.t 2 f g (θ w) = flag p.cut p.mass p.M p.t 2 f g w) :
    ∀ᵐ w ∂P.restrict p.cut, ∀ c C : ℝ, n.hit c C (θ w) = p.hit c C w := by
  filter_upwards [pull] with w hw c C
  rw [← flag_eq_hit n,← flag_eq_hit p,time]
  exact hw _ _

theorem AtLabel.mass_pull
    (data : AtLabel p n μ X N ρ f θ η δ b c C c₂ C₂)
    (time : n.t = p.t) (maps : MapsTo θ p.cut n.cut) :
    FixedPull P p.cut θ p.t 2 n.M p.M := by
  intro s hs
  have hm := data.edit.forward.move.pull
    (p := fun w => ∀ v : ℝ≥0, v ≤ 2-n.t →
      n.M (v+n.t) w = gapAt n.cut X n.t id η v w) data.minusMass
  filter_upwards [hm,ae_restrict_of_ae data.exit.matching,data.edit.left,
    ae_restrict_mem (F.le p.t _ p.mc)] with w minus plus back hw
  rw [time] at minus
  have pos := plus (s-p.t) (tsub_le_tsub_right hs.2 p.t)
  have neg := minus (s-p.t) (tsub_le_tsub_right hs.2 p.t)
  rw [tsub_add_cancel_of_le hs.1] at pos neg
  rw [pos,neg]
  simp only [gapAt,afterCut,indicator_of_mem hw,indicator_of_mem (maps hw),id_eq,back]

end SHEUnified.PairFive.Restart
