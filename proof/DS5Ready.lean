import DS5Aggregate

/-! No uniform mass bound on regularized laws is postulated. The same
    starting measure and the exact heat martingale give equality at time two. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}

open Unified.Local16
universe v

def Terminal (P : Measure Ω) (Y : Paths.Process Ω) (μ : State) : Prop :=
  Measurable (massTwo Y) ∧ Integrable (massTwo Y) P ∧
    (∫ ω, massTwo Y ω ∂P) = (μ.mass:ℝ)

theorem terminal (init : ∀ᵐ w ∂P, X 0 w = μ)
    (hm : Martingale (fun t w => ((X t w).mass:ℝ)) F P) :
    Terminal P X μ := by
  refine ⟨((hm.1 2).measurable.mono (F.le _) le_rfl),hm.integrable 2,?_⟩
  have eq : (∫ w, ((X 0 w).mass:ℝ) ∂P) = ∫ w, massTwo X w ∂P := by
    simpa only [setIntegral_univ,massTwo] using
      hm.setIntegral_eq (show (0:ℝ≥0) ≤ 2 by norm_num) (MeasurableSet.univ (m:=F 0))
  rw [← eq]
  have start : (fun w => ((X 0 w).mass:ℝ)) =ᵐ[P] fun _ => (μ.mass:ℝ) :=
    init.mono fun _ hw => by dsimp only; rw [hw]
  rw [integral_congr_ae start,integral_const]
  simp

theorem actual (run : CutRun z μ Y T₀ α γ ξ R k b c C c₂ p₀) :
    letI := z.m
    letI := z.pr
    Terminal z.P Y μ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨_,x,br⟩ := run
  rcases br with ⟨_,reg,W,room,path,_⟩ | ⟨j,_,reg,J,room,path,_⟩
  · exact terminal path.data.initial (white_regularized_bounds path le_rfl).1.heat.martingale
  · exact terminal path.data.initial (marked_regularized_bounds path le_rfl).1.heat.martingale

def Certified (z : Stage.{u,w} q H a β K A D hq hk) (Y : Paths.Process z.Ω)
    (T₀ : labels z.h → z.Ω → z.Ω) (μ : State) (c C V M m₀ : ℝ) (L : ℝ≥0) : Prop :=
  letI := z.m
  letI := z.pr
  Terminal z.P Y μ ∧ Ready z Y T₀ c C V M m₀ L

set_option maxHeartbeats 2800000 in
theorem uniform {ι : Type v}
    (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (power : k = (3-α)/(2*(α-α*γ))) (scale : a = k + 1/2)
    (hH : a < H) (gap : q * H < β)
    (z : ι → Stage.{u,w} q H a β K A D hq hk)
    (X : ∀ i, Paths.Process (z i).Ω)
    (θ : ∀ i, labels (z i).h → (z i).Ω → (z i).Ω)
    (ξ₀ R₀ : ℝ → ℝ) {c₀ s : ℝ}
    (hb : 0 < b) (hA : 0 < A) (hc : 0 < c₀) (hC : 0 < C)
    (h₂ : 0 < c₂) (hp : 0 < p₀) (hs : 0 < s)
    (data : ∀ i, (z i).h < s →
      CutRun (z i) μ (X i) (θ i) α γ (ξ₀ (z i).h) (R₀ (z i).h) k b (c₀/2) C c₂ p₀)
    (hm : 0 < m₀)
    (input : ∀ i, (z i).h < s → Available (z i) (θ i) L m₀) :
    0 < c₂*b*p₀*m₀ ∧ 0 < c₀/2 * (1/2:ℝ)^H ∧
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1/8 ∧ δ < s ∧
      ∀ i, (z i).h ≤ δ → Certified (z i) (X i) (θ i) μ (c₀/2) C (c₂*b*p₀) M m₀ L := by
  obtain ⟨_,_,_,hv,hd,M,δ,hM,hδ,ht,hs',all⟩ := detection_cut_only hα hγ power scale hH gap
    z X θ ξ₀ R₀ hb hA hc hC h₂ hp hs data
  refine ⟨mul_pos hv hm,hd,M,δ,hM,hδ,ht,hs',?_⟩
  intro i hi
  have run := data i (hi.trans_lt hs')
  exact ⟨actual run,aggregate run (all i hi).1 (input i (hi.trans_lt hs')) (all i hi).2 hv hm⟩

#print axioms terminal
#print axioms actual
#print axioms uniform
end DS5.Grid
