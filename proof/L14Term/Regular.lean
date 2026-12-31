import L14Term.Diagonal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal
open Unified.Local17.Physical
namespace SHEUnified.L14Term
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
attribute [local instance] ambient_polish ambientMeas ambientBorel
variable {m : ℕ} {i : Option Stable.Index} {γ : ℝ}
    {r : ℕ → Family.{0} m} {ν : ℕ → Fin m → FM} {μ : Fin m → FM}



open SHEUnified.Group12.Terminal
set_option maxHeartbeats 230000

theorem white_all_limit (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    {c : ℕ → Scheme 2} (reg : (config (γ := γ)
      (show RootAux.Admissible 2 γ from ⟨by norm_num,le_rfl,hg.1,hg.2⟩)).Regime c .power)
    (init : ∀ k, Tendsto (fun n => ν n k) atTop (𝓝 (μ k)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n k, ClockRoot.WhiteEquation (W n) (c n) γ (ν n k) ((r n).Y k) ((r n).v k))
    (k : Fin m) :
    Tendsto (fun n => terminalDist (r n) k) atTop (𝓝 (Group12.Terminal.marginal (i:=none) hg (μ k))) := by
  let ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hp
  obtain ⟨χ,_,mono⟩ := strictMono_subseq_of_tendsto_atTop hp
  obtain ⟨φ,S,B,v,Z,_,hz,_,slices⟩ :=
    (regularization_limit_white (r:=r) ok reg init W eq).2 (ψ ∘ χ) mono
  have law := DotIntegrals.Regularization.Spectral.white_power ok (hz k) 1
  have d := slices 1 (fun _ => k) (fun _ => 1) (fun _ => zero_lt_one)
  have l := d.continuous_comp (g := fun z : Ambient m × (Fin 1 → FM) => z.2 0)
    ((continuous_apply _).comp continuous_snd)
  refine ⟨χ ∘ φ,mapped_limit l (fun n => ?_) law.symm⟩
  let j := ψ (χ (φ n))
  obtain ⟨ha,_⟩ := eq j k
  exact dist_eq (r j) k ((ha.adapted 1).mono ((r j).S.ℱ.le 1) le_rfl)

theorem jump_all_limit {e : Stable.Index} (hg : 1 / e.val ≤ γ ∧ γ < 1)
    {c : ℕ → Scheme e.val} (reg : (config (γ := γ)
      (show RootAux.Admissible e.val γ from ⟨e.property.1,e.property.2.le,hg.1,hg.2⟩)).Regime c .power)
    (init : ∀ k, Tendsto (fun n => ν n k) atTop (𝓝 (μ k)))
    (W : ∀ n, Stable.MarkedPRM e (r n).S.P (r n).S.ℱ)
    (eq : ∀ n k, ClockRoot.MarkedEquation (W n) (c n) γ (ν n k) ((r n).Y k) ((r n).v k))
    (k : Fin m) :
    Tendsto (fun n => terminalDist (r n) k) atTop (𝓝 (Group12.Terminal.marginal (i:=some e) hg (μ k))) := by
  let ok : RootAux.Admissible e.val γ := ⟨e.property.1,e.property.2.le,hg.1,hg.2⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hp
  obtain ⟨χ,_,mono⟩ := strictMono_subseq_of_tendsto_atTop hp
  obtain ⟨φ,S,B,v,Z,_,hz,_,slices⟩ :=
    (regularization_limit_jump (r:=r) (α:=e) ok reg init W eq).2 (ψ ∘ χ) mono
  have law := DotIntegrals.Regularization.Spectral.jump_power ok (hz k) 1
  have d := slices 1 (fun _ => k) (fun _ => 1) (fun _ => zero_lt_one)
  have l := d.continuous_comp (g := fun z : Ambient m × (Fin 1 → FM) => z.2 0)
    ((continuous_apply _).comp continuous_snd)
  refine ⟨χ ∘ φ,mapped_limit l (fun n => ?_) law.symm⟩
  let j := ψ (χ (φ n))
  obtain ⟨ha,_⟩ := eq j k
  exact dist_eq (r j) k ((ha.adapted 1).mono ((r j).S.ℱ.le 1) le_rfl)


theorem white_stages (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    (M : Fin 2 → FM) (c : ℕ → Scheme 2) :
    ∃ R : ℕ → Family.{0} 2, ∃ W : ∀ n, WhiteNoise (R n).S.P (R n).S.ℱ,
      (∀ n k, ClockRoot.WhiteEquation (W n) (c n) γ (M k) ((R n).Y k) ((R n).v k)) ∧
      (∀ n, ∀ᵐ ω ∂(R n).S.P, OrderedPaths M (R n).Y ω) := by
  have step (n : ℕ) : ∃ R : Family.{0} 2, ∃ W : WhiteNoise R.S.P R.S.ℱ,
      (∀ k, ClockRoot.WhiteEquation W (c n) γ (M k) (R.Y k) (R.v k)) ∧
      (∀ᵐ ω ∂R.S.P, OrderedPaths M R.Y ω) := by
    obtain ⟨Ω,m,P,pr,F,fc,fr,W,X,v,p,o⟩ := gaussian_ordered M (c n) hg.1 hg.2
    exact ⟨⟨⟨Ω,P,F⟩,X,v⟩,W,fun k => ⟨(p k).data,(p k).equation⟩,o⟩
  choose R W eq ord using step
  exact ⟨R,W,eq,ord⟩

theorem jump_stages (e : Stable.Index) (hg : 1 / e.val ≤ γ ∧ γ < 1)
    (M : Fin 2 → FM) (c : ℕ → Scheme e.val) :
    ∃ R : ℕ → Family.{0} 2, ∃ W : ∀ n, Stable.MarkedPRM e (R n).S.P (R n).S.ℱ,
      (∀ n k, ClockRoot.MarkedEquation (W n) (c n) γ (M k) ((R n).Y k) ((R n).v k)) ∧
      (∀ n, ∀ᵐ ω ∂(R n).S.P, OrderedPaths M (R n).Y ω) := by
  have step (n : ℕ) : ∃ R : Family.{0} 2, ∃ W : Stable.MarkedPRM e R.S.P R.S.ℱ,
      (∀ k, ClockRoot.MarkedEquation W (c n) γ (M k) (R.Y k) (R.v k)) ∧
      (∀ᵐ ω ∂R.S.P, OrderedPaths M R.Y ω) := by
    obtain ⟨Ω,m,P,pr,F,fc,fr,W,X,v,p,o⟩ := stable_ordered M e (c n) hg.1 hg.2
    exact ⟨⟨⟨Ω,P,F⟩,X,v⟩,W,fun k => ⟨(p k).data,(p k).equation⟩,o⟩
  choose R W eq ord using step
  exact ⟨R,W,eq,ord⟩

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.white_all_limit
#print axioms SHEUnified.L14Term.jump_all_limit
#print axioms SHEUnified.L14Term.white_stages
#print axioms SHEUnified.L14Term.jump_stages
