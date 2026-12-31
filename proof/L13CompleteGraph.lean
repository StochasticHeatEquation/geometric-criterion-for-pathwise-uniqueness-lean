import L13Mild
import MPInterface
import Stopped13

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Caps
open AnyRank.Refinement
open Unified.Group16Stop
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} {W : Driver P F R}
   {x y : Ω → H}

variable {c d : Fin R.width → Time P}


theorem graph_local (W : Driver P F R) : GraphLocal W := by
  intro t c d x y σ hx hy hσ he
  apply AnyRank.MP.stop_eq hσ hx hy
  intro i
  filter_upwards [ae_restrict_of_ae (he i)] with z hz
  filter_upwards [hz] with ω hw h
  exact hw (Real.toNNReal_le_iff_le_coe.mpr h)

theorem source_version {g : Ω → ℝ → H}
    (mg : Measurable (Function.uncurry g))
    (ag : ∀ r ∈ Ioc (0:ℝ) (t:ℝ), Measurable[F r.toNNReal] (fun ω => g ω r))
    (hg : Density P t g) : HasVersion P F t g := AnyRank.MP.density mg ag hg

def Inputs (F : Filtration ℝ≥0 m) (t : ℝ≥0) (c : Fin R.width → Time P) : Prop :=
  c ∈ closure (Set.range (fun p : Sample R P F 0 t => input p))

lemma inputs_of_ito (hc : Ito R W 0 t c x) : Inputs (R:=R) F t c := by
  obtain ⟨p,hp,_⟩ := hc.approx
  exact mem_closure_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall fun n => ⟨p n,rfl⟩)

lemma ito_of_inputs (W : Driver P F R) (h : Inputs (R:=R) F t c) : ∃ y, Ito R W 0 t c y := by
  obtain ⟨a,ha,hl⟩ := mem_closure_iff_seq_limit.mp h
  choose p hp using ha
  apply Cross.ito_of_steps W p
  intro i
  refine (tendsto_pi_nhds.mp hl i).congr' (Eventually.of_forall fun n => ?_)
  exact congrFun (hp n).symm i

lemma inputs_limit {u : ℕ → Fin R.width → Time P} (hu : ∀ n, Inputs (R:=R) F t (u n))
    (hl : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (c i))) : Inputs (R:=R) F t c :=
  isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr hl) (Eventually.of_forall hu)

lemma nested_limit {u : ℕ → Time P} {x : Time P} (hu : Tendsto u atTop (𝓝 x))
    {y : ℝ → Ω → H} (he : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, Tendsto (fun n => u n r ω) atTop (𝓝 (y r ω))) :
    ∀ᵐ r ∂volume, ⇑(x r) =ᵐ[P] y r := by
  obtain ⟨a,ha,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [h₁,he] with z hz he'
  obtain ⟨b,hb,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  filter_upwards [h₂,he'] with ω hw hw'
  exact tendsto_nhds_unique hw ((hw'.comp ha.tendsto_atTop).comp hb.tendsto_atTop)

lemma subseq_nested {u : ℕ → Fin R.width → Time P} (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (c i)))
    (i : Fin R.width) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ᵐ r ∂volume, ∃ b : ℕ → ℕ, StrictMono b ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => u (a (b n)) i r ω) atTop (𝓝 (c i r ω)) := by
  obtain ⟨a,ha,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp (hu i)).exists_seq_tendsto_ae
  refine ⟨a,ha,?_⟩
  filter_upwards [h₁] with r hr
  exact (tendstoInMeasure_of_tendsto_Lp hr).exists_seq_tendsto_ae

end AnyRank.Caps
#print axioms AnyRank.Caps.source_version
#print axioms AnyRank.Caps.graph_local
#print axioms AnyRank.Caps.ito_of_inputs
