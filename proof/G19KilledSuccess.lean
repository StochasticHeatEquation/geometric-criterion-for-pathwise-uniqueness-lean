import G19KilledMild

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Killed
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cminus : Set Ω} {Θ : Ω → Ω}
    {D : Dynamics Ω t T}

/-- Only density uniqueness in the original filtration for one common
start and multiplier is used. No mass comparison or coupling is assumed. -/
def FieldUnique (D : Dynamics Ω t T) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : Start Ω) (b : Field Ω) : Prop :=
  ∀ (u v : Field Ω) (Y Z : Process Ω), Mild D P F μ b u Y → Mild D P F μ b v Z →
    ∀ᵐ w ∂P, read u w =ᵐ[strip t T] read v w

theorem fixed_mass_eq {μ : Start Ω} {b u v : Field Ω} {Y Z : Process Ω}
    (co : Consistent D P) (uniq : FieldUnique D P F μ b)
    (hu : Mild D P F μ b u Y) (hv : Mild D P F μ b v Z) (s : ℝ≥0) (hs : s ∈ Icc t T) :
    Y s =ᵐ[P] Z s := by
  have ed : equalOn P t T (drive (D.massKernel s) b u) (drive (D.massKernel s) b v) := by
    filter_upwards [uniq u v Y Z hu hv] with w hw
    filter_upwards [hw] with p hp
    simp only [drive,hp]
  filter_upwards [hu.2.2 s hs,hv.2.2 s hs,co.scalar _ _ ed] with w h k e
  rw [h,k,e]

/-- An abstract specialization to the deterministic killed propagator.
The restricted future identities are needed separately for Θ and id.
The latter cuts the positive solution down to the same masked start.
There is no assumed identity of the two killed masses. -/
theorem killed_success_pullback (co : Consistent D P)
    (tr : Transport P C Θ) (hc : MeasurableSet[F t] C) (ha : causal F C Θ t T)
    (maps : MapsTo Θ C Cminus) (ht : t ≤ T)
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    (hμ : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w)
    (hb : ∀ᵐ z ∂(P.restrict C).prod (strip t T), read bm (Θ z.1) z.2 = read bp z.1 z.2)
    (fm : Future D P F C Θ bm) (fp : Future D P F C id bp)
    (uniq : FieldUnique D P F (C.indicator μp) bp)
    (hm : Mild D P F μm bm um Ym) (hp : Mild D P F μp bp up Yp)
    (ym : Right P t T Ym) (yp : Right P t T Yp)
    (mm : Right P t T Mm) (mp : Right P t T Mp) (em : FixedPull P C Θ t T Mm Mp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cminus Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have a := mild_star co tr hc ha fm hμ (sameMultiplier_prod hb) hm
  have hi : ∀ᵐ w ∂P.restrict C, μp (id w) = μp w := ae_of_all _ fun _ => rfl
  have bi : sameMultiplier P C id t T bp bp :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
  have b := mild_star co (transport_id P C) hc (causal_id hc) fp hi bi hp
  refine success_pullback_fixed tr (F.le t _ hc) maps ht ym yp mm mp ?_ em
  intro s hs
  have e := fixed_mass_eq co uniq a b s hs
  filter_upwards [ae_restrict_of_ae e,ae_restrict_mem (F.le t _ hc)] with w h hw
  simpa only [cutMass,indicator_of_mem hw,id_eq] using h

end SHEUnified.Group19.Killed
end

#check @SHEUnified.Group19.Killed.FieldUnique
#print axioms SHEUnified.Group19.Killed.FieldUnique
#check @SHEUnified.Group19.Killed.fixed_mass_eq
#print axioms SHEUnified.Group19.Killed.fixed_mass_eq
#check @SHEUnified.Group19.Killed.killed_success_pullback
#print axioms SHEUnified.Group19.Killed.killed_success_pullback
