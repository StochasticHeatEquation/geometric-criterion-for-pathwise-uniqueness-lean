import STV8Original
import GrowthOriginal19
import DS5V10Inputs
import Unified.L15Boundary.SelectSpectrum

/-! Uniform growth in the success-transfer convention, on the actual weak paths. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local17.Physical
open Unified.Theory07.Killing (s s_pos)
open SHEClosed.Joint (scaling)
open SHEUnified.BoundaryFive
open scoped NNReal ENNReal
namespace DS5.Success.V8
set_option maxHeartbeats 4000000
universe v z
variable {α γ ρ : ℝ}

theorem some_return_from_rate (h : ReturnExponent.{z} α γ ρ) :
    SomeReturn.{z} α γ ρ := by
  obtain ⟨Ω,m,P,ip,F,fc,fr,X,u,sol,c,C,hc,ev⟩ := h
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  change 0 < b at hb
  let δ := min (b/2) (1/2)
  have hp : 0 < δ := lt_min (by positivity) (by norm_num)
  have hl : δ < b := (min_le_left _ _).trans_lt (by linarith)
  have hu : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have est := sub (show δ ∈ Ioo (0:ℝ) b from ⟨hp,hl⟩)
  have ord : c ≤ C := le_of_mul_le_mul_right (est.1.trans est.2)
    (Real.rpow_pos_of_pos hp ρ)
  refine ⟨Ω,m,P,ip,F,fr,fc,X,u,?_,c,C,δ,hc,ord,hp,hu,?_⟩
  · rcases sol with ⟨hα,W,hW⟩ | jump
    · exact Or.inl ⟨W,hα,hW⟩
    · exact Or.inr jump
  · intro l hl' hδ
    exact sub (show l ∈ Ioo (0:ℝ) b from ⟨hl',hδ.trans_lt hl⟩)

theorem return_on_actual_law (ok : RootAux.Admissible α γ)
    (h : ReturnExponent.{z} α γ ρ) : ManyLog.Return.{0} α γ ρ := by
  let a : 1 < α ∧ α ≤ 2 := ⟨ok.lower,ok.upper⟩
  let g : 1/α ≤ γ ∧ γ < 1 := ⟨ok.power, ok.sub⟩
  let w := selectSpectrum a g
  have e : ρ = w.rho := w.equal_return a g (some_return_from_rate h)
  rw [e]
  exact Gain37.paper_return w.witness

theorem estimate_of_dual (dual : L29Shape.DualStatement) :
    OrderedGrowthEstimate.{v,z} α γ ρ := by
  intro ok ret strict c C H ε hc hcC hH he
  have r := return_on_actual_law ok ret
  obtain ⟨U,δ,hU,hδ,go⟩ :=
    SHEUnified.DC30.Growth19.original_weak_dual.{v,0}
      dual ok.lower ok.upper ok.power ok.sub r strict hc hcC hH he
  refine ⟨U,zero_lt_one.trans_le hU,?_⟩
  have lim : Tendsto s atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with J hj
  have e : ((2:ℝ)^J)⁻¹ = s J := by simp [s]
  have bnd := go J
  dsimp only at bnd
  rw [e] at bnd
  obtain ⟨η,R,hη,_,run⟩ := bnd (le_of_lt hj)
  refine ⟨η,R,hη,?_⟩
  intro Ω m P ip F fc fr D b x y X Y u v d π hξ hA hx hy ho init
  have cover : Icc (-R) R ⊆ b.A := by
    rcases ok.upper.eq_or_lt with eq | lt
    · rw [b.full eq]
      exact subset_univ _
    · exact hA lt
  let _ : IsProbabilityMeasure π := init.2.1
  have tube := run D b d π x y X Y u v hξ cover init.2.2.2.1 init.2.2.2.2.1
    init.2.2.1 (by
      rw [← ofReal_integral_eq_lintegral_ofReal init.2.2.2.2.2.1
        (ae_of_all _ fun z => show (0:ℝ) ≤ z^4 by positivity)]
      exact ENNReal.ofReal_le_ofReal init.2.2.2.2.2.2.1) (by
      intro t ht
      have pos := (s_pos J).trans_le ht.1
      exact DS5.V10.heat_bound y (by positivity) (init.2.2.2.2.2.2.2 t ht)) hx hy ho
  exact tube.2.2

end DS5.Success.V8

