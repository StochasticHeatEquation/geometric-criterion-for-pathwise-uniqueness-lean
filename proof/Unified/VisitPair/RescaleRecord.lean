import Unified.VisitPair.RescalePair

/- Realize the focused ordered pair with the original B106 record. Unlike
a comparison of marginals this realizes both endpoints simultaneously. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16 Local18.Focus
open Local17.Physical (powerIndex)
open G23.JointLaw (WhiteData WhiteLaw MarkedData MarkedLaw)
open Group17.StableArray (fullArray)

universe w
variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {α γ u : ℝ} {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}

theorem record_focus {D : Type*} [MeasurableSpace D] {ρ : Measure D}
    {T : Ω → D} {f : State × D → State} (hp : MeasurePreserving T P ρ)
    (hu : 0 < u)
    (solve : ∀ μ, ∃ X v, SchemePath d b.scheme γ μ X v ∧
      ∀ᵐ ω ∂P, X u.toNNReal ω = f (μ,T ω)) (x H C₂ : ℝ) :
    FocusRealization.{w,_} α γ ρ f u (powerIndex α γ) x b.ξ b.A H C₂ := by
  intro μ ν _ hs hz
  obtain ⟨X,v,hX,hx⟩ := solve (μ+ν)
  obtain ⟨Y,v',hY,hy⟩ := solve μ
  let k := powerIndex α γ
  let hT := Real.toNNReal_pos.mpr hu
  obtain ⟨hξ,hA,p,q⟩ := Dilation.pair (d:=d) (b:=b) hu x hX hY
  let t : Trial.{w} α γ :=
    { Ω := Ω, P := P, F := Local17.Zoom.changed F hT, d := Dilation.driver d hT x,
      b := Dilation.params b hT k x, μ := focus u k x μ, ν := focus u k x ν,
      supp := hs, size := hz, X := scaledPath u k x X, Y := scaledPath u k x Y,
      v := Local17.Zoom.field u.toNNReal k x v, v' := Local17.Zoom.field u.toNNReal k x v',
      x := p, y := q }
  refine ⟨t,hξ,hA,rfl,rfl,T,hp,?_,?_⟩
  · filter_upwards [hx] with ω he
    change scaledPath u k x X 1 ω = _
    rw [scaledPath,mul_one,he]
  · filter_upwards [hy] with ω he
    change scaledPath u k x Y 1 ω = _
    rw [scaledPath,mul_one,he]

theorem white_focus_family (W : WhiteNoise P F) (b : Strong.Fixed 2)
    (ok : RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws WhiteData) (_ : IsMarkovKernel K) (f : Strong.Reader WhiteData),
      Strong.RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f ∧
      ∀ u : ℝ, 0 < u → ∀ x H C₂ : ℝ, FocusRealization.{w,0} 2 γ ρ
        (readAt f u.toNNReal) u (powerIndex 2 γ) x b.ξ b.A H C₂ := by
  obtain ⟨ρ,hρ,K,hK,f,hf,_,hw⟩ := Strong.white_regular_input.{w} b.regular ok
  obtain ⟨hp,hs⟩ := hw W
  refine ⟨ρ,hρ,K,hK,f,hf,?_⟩
  intro u hu
  refine record_focus (d:=.white W) (b:=b) (γ:=γ) (f:=readAt f u.toNNReal) hp hu ?_
  intro σ
  exact ⟨_,_,(hs σ).1,ae_of_all _ (fun _ => rfl)⟩

theorem marked_focus_family {a : Stable.Index} (N : Stable.MarkedPRM a P F)
    (b : Strong.Fixed a.val) (ok : RootAux.Admissible a.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws MarkedData) (_ : IsMarkovKernel K) (f : Strong.Reader MarkedData),
      Strong.RepresentsFamily (MarkedLaw.{0} (α:=a) b.regular γ) ρ K f ∧
      ∀ u : ℝ, 0 < u → ∀ x H C₂ : ℝ, FocusRealization.{w,0} a.val γ ρ
        (readAt f u.toNNReal) u (powerIndex a.val γ) x b.ξ b.A H C₂ := by
  obtain ⟨ρ,hρ,K,hK,f,hf,_,hw⟩ := Strong.marked_regular_input.{w} a b.regular ok
  obtain ⟨hp,hs⟩ := hw N
  refine ⟨ρ,hρ,K,hK,f,hf,?_⟩
  intro u hu
  refine record_focus (d:=.marked N) (b:=b) (γ:=γ) (f:=readAt f u.toNNReal) hp hu ?_
  intro σ
  exact ⟨_,_,(hs σ).1,ae_of_all _ (fun _ => rfl)⟩

end Unified.VisitPair
