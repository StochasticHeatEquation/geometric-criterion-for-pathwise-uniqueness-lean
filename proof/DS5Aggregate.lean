import DS5Matched
import Unified.L15Boundary.CutDetection

/-! The exact original finite family, with the natural numbering of its
    labels up to an equivalence. Constants are shared by every sign and label. -/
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

theorem lp_of_square {f g : Ω → ℝ} (meas : Measurable f) (eq : f =ᵐ[P] g)
    (ig : Integrable (fun x => (g x)^2) P) (bg : (∫ x, (g x)^2 ∂P) ≤ M) :
    MemLp f 2 P ∧ lpNorm f 2 P ≤ Real.sqrt M := by
  have ae : (fun x => (f x)^2) =ᵐ[P] fun x => (g x)^2 :=
    eq.mono fun x hx => congrArg (fun y : ℝ => y^2) hx
  refine ⟨(memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mpr (ig.congr ae.symm),?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      meas.aestronglyMeasurable]
  have e : (∫ x, (f x)^2 ∂P) ≤ M := (integral_congr_ae ae).trans_le bg
  simpa [Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] using Real.sqrt_le_sqrt e

def Available (z : Stage.{u,w} q H a β K A D hq hk) (T₀ : labels z.h → z.Ω → z.Ω)
    (L : ℝ≥0) (m₀ : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  (∀ i, Invariant (z.d true i) (z.d false i) (T₀ i) L) ∧
    m₀ ≤ ∫ x, ∑ i, (z.d true i).w x ∂z.P

def Ready (z : Stage.{u,w} q H a β K A D hq hk) (Y : Paths.Process z.Ω)
    (T₀ : labels z.h → z.Ω → z.Ω) (c C V M m₀ : ℝ) (L : ℝ≥0) : Prop :=
  letI := z.m
  letI := z.pr
  ∃ n : ℕ, ∃ e : Fin n → Entry z.P Y c H L, ∃ σ : Fin n ≃ labels z.h,
    (∀ i, Match (z.d true (σ i)) (z.d false (σ i)) (T₀ (σ i)) C (e i)) ∧
    MemLp (Wp e) 2 z.P ∧ lpNorm (Wp e) 2 z.P ≤ Real.sqrt M ∧
    MemLp (Wm e) 2 z.P ∧ lpNorm (Wm e) 2 z.P ≤ Real.sqrt M ∧
    V*m₀ ≤ ∫ x, Wp e x ∂z.P

theorem rows (run : CutRun z μ Y T₀ α γ ξ R k b c C c₂ p₀)
    (cuts : ReadCuts z Y T₀ c C U V) (data : Available z T₀ L m₀) :
    letI := z.m
    letI := z.pr
    ∀ i, ∃ e : Entry z.P Y c H L, Match (z.d true i) (z.d false i) (T₀ i) C e := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨_,x,br⟩ := run
  intro i
  rcases br with ⟨_,reg,W,room,path,_,ed⟩ | ⟨j,_,reg,J,room,path,_,ed⟩
  · obtain ⟨η,δ,s⟩ := ed i
    exact match_one z.hh (data.1 i) (cuts i) s.edits.edit s.edits.maps
  · obtain ⟨η,δ,s⟩ := ed i
    exact match_one z.hh (data.1 i) (cuts i) s.edits.edit s.edits.maps

theorem aggregate (run : CutRun z μ Y T₀ α γ ξ R k b c C c₂ p₀)
    (cuts : ReadCuts z Y T₀ c C U V) (data : Available z T₀ L m₀) (both : z.both c C M)
    (hv : 0 < V) (hm : 0 < m₀) : Ready z Y T₀ c C V M m₀ L := by
  letI := z.m
  letI := z.pr
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  choose e he using rows run cuts data
  let n := Fintype.card (labels z.h)
  let σ : Fin n ≃ labels z.h := (Fintype.equivFin _).symm
  let E := e ∘ σ
  let val := fun s i x => (z.d s i).w x / z.h^a * (z.d s i).hit c C x
  let S := fun s x => ∑ i, val s i x
  have pe : Wp E =ᵐ[z.P] S true := by
    filter_upwards [ae_all_iff.mpr (fun i => (he i).pos)] with x hx
    change (∑ i, (e (σ i)).wp x) = ∑ i, val true i x
    rw [σ.sum_comp (fun i => (e i).wp x)]
    exact Finset.sum_congr rfl (fun i _ => hx i)
  have ne : Wm E =ᵐ[z.P] S false := by
    filter_upwards [ae_all_iff.mpr (fun i => (he i).neg)] with x hx
    change (∑ i, (e (σ i)).wm x) = ∑ i, val false i x
    rw [σ.sum_comp (fun i => (e i).wm x)]
    exact Finset.sum_congr rfl (fun i _ => hx i)
  have mp : Measurable (Wp E) := Finset.measurable_fun_sum _ fun i _ =>
    (E i).mb.indicator (E i).mp
  have mn : Measurable (Wm E) := Finset.measurable_fun_sum _ fun i _ =>
    (E i).mb.indicator (E i).mm
  obtain ⟨ip,bp⟩ := lp_of_square mp pe (both true).1 (both true).2
  obtain ⟨im,bm⟩ := lp_of_square mn ne (both false).1 (both false).2
  have lo : V*m₀ ≤ ∫ x, S true x ∂z.P := (cuts.weighted_success hv hm data.2).2.2
  exact ⟨n,E,σ,fun i => he (σ i),ip,bp,im,bm,lo.trans_eq (integral_congr_ae pe.symm)⟩

#print axioms lp_of_square
#print axioms rows
#print axioms aggregate
end DS5.Grid
