import Unified.Laplace30.VisitFinite
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Coarse
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}


open ShortTransfer MarkedGrid
variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Strong.Fixed δ.val} {a : RootAux.Admissible δ.val γ} {g : ℝ →ᵇ ℝ}

variable {f : ℝ → ℝ} {L : ℝ} {ok : RootAux.Admissible α γ}

theorem transfer_convex (p : DualOrder.Physical d B γ U) (ht : 0 < T)
    (hs : SchemeTerminal.{u} (ofFixed B) γ T K) (ok : RootAux.Admissible α γ)
    (cv : ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) →
      StartConvex (fun μ => ∫ ω, payoff g (U μ T ω) ∂P))
    (mul : ∀ {g : ℝ → ℝ} {L : ℝ}, Test g L → Multiplies (value K g))
    (hf : Test f L) : StartConvex (value K f) := by
  refine (all_borel_order hs.prob (hs.mean ht) ?_ hf).1
  intro g M tg cg _
  refine ⟨?_,mul tg⟩
  let w : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g cg M
    (fun x => (Real.norm_of_nonneg (tg.nonneg x)).le.trans (tg.bound x))
  have he : value K g = fun μ => ∫ ω, payoff w (U μ T ω) ∂P := by
    rw [hs.law_eq_actual ok p]
    funext μ
    exact DualOrder.law_value (U:=U) ht (p.heat μ) (f:=g) (L:=M)
      ⟨tg.measurable,tg.nonneg,tg.bound⟩
  rw [he]
  exact cv w tg.nonneg

theorem actual_convex (p : DualOrder.Physical d B γ U) (ht : 0 < T)
    (r : DualOrder.ReadingTasks T U d B ok)
    (hs : SchemeTerminal.{u} (ofFixed B) γ T K)
    (hf : Test f L) : StartConvex (value K f) :=
  transfer_convex p ht hs ok (fun _ => actual_continuous_convex p ht r)
    (fun h => r3_borel p ht r hs h) hf

theorem reference_convex (ht : 0 < T) (r : MarkedReference.{u} b a T)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    (hf : Test f L) : StartConvex (value K f) := by
  have mul := fun {g : ℝ → ℝ} {M : ℝ} (h : Test g M) => reference_borel ht r hs h
  obtain ⟨Λ,n,Q,ip,G,iG,jG,D,V,p,w⟩ := r
  let _ := n
  let _ := ip
  let _ := iG
  let _ := jG
  rcases w with w|⟨H,hH,h⟩
  · exact actual_convex (ok:=a) p ht w hs hf
  · exact transfer_convex p ht hs a (fun _ => ae_continuous_convex hH p h)
      (fun hg => mul hg) hf

theorem white_convex (ok : RootAux.Admissible 2 γ) (r : Regularization 2)
    (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K) (hf : Test f L) :
    StartConvex (value K f) := by
  obtain ⟨Λ,n,Q,ip,G,iG,jG,D,_,_,_,_⟩ := hs 0
  let _ := n
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨W,_⟩ := DualOrder.white_case D rfl
  obtain ⟨V,p⟩ := DualOrder.physical_exists (.white W) r.asFixed ok
  exact actual_convex (ok:=ok) p ht True.intro hs hf

theorem near_convex (ok : RootAux.Admissible α γ) (h : StableNear.{u} α γ)
    (ht : 0 < T) :
    ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
    ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D →
    ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ {f : ℝ → ℝ} {L : ℝ}, Test f L → StartConvex (value K f) := by
  rcases ok.upper.eq_or_lt with ha|ha
  · subst α
    exact ⟨1,1,zero_lt_one,zero_lt_one,fun r _ _ _ hs _ _ hf => white_convex ok r ht hs hf⟩
  · let δ : Stable.Index := ⟨α,ok.lower,ha⟩
    obtain ⟨ξ,R,hξ,hR,H⟩ := h δ rfl ok T ht
    refine ⟨ξ,R,hξ,hR,?_⟩
    intro r hx hr K hs f L hf
    exact reference_convex ht (H r.asFixed ⟨hx,hr⟩ ⟨K,hs⟩) hs hf

theorem sides_convex (ok : RootAux.Admissible α γ) (h : StableSides.{u} α γ)
    (r : Regularization α) (ht : 0 < T)
    (hs : SchemeTerminal.{u} r γ T K) (hf : Test f L) :
    StartConvex (value K f) := by
  rcases ok.upper.eq_or_lt with ha|ha
  · subst α
    exact white_convex ok r ht hs hf
  · let δ : Stable.Index := ⟨α,ok.lower,ha⟩
    have ref : MarkedReference.{u} (δ:=δ) r.asFixed ok T := by
      apply reference_from_realization (δ:=δ) (b:=r.asFixed) (a:=ok) (T:=T) ⟨K,hs⟩
      intro Λ n Q ip G iG jG N
      obtain ⟨V,p,l,c⟩ := h δ rfl Λ Q G N r.asFixed ok T ht
      exact ⟨V,p,.inl ⟨l,c⟩⟩
    exact reference_convex ht ref hs hf

end Unified.Laplace30.Coarse
