import Old104ConcreteControl
import Old104ConcreteParameter
noncomputable section
namespace Old104Adapter
open Old104Semantic CertDot
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option exponentiation.threshold 512

theorem zip_sum_fin (a b : List ℤ) (n : ℕ) (ha : a.length=n) (hb : b.length=n) :
    (List.zipWith (·*·) a b).sum =
      ∑ i : Fin n, (a[i.val]?.getD 0)*(b[i.val]?.getD 0) := by
  let f : Fin n → ℤ := fun i => (a[i.val]?.getD 0)*(b[i.val]?.getD 0)
  have e : List.zipWith (·*·) a b = List.ofFn f := by
    apply List.ext_getElem
    · simp [ha,hb]
    intro i h₀ h₁
    have hA : i<a.length := by simpa [ha] using (show i<n by simpa using h₁)
    have hB : i<b.length := by simpa [hb] using (show i<n by simpa using h₁)
    simp [f,List.getElem_zipWith,List.getElem?_eq_getElem hA,List.getElem?_eq_getElem hB]
  rw [e,List.sum_ofFn]

theorem old_quantized_mem {n : ℕ} {a b : List ℤ} {x y : Fin n → ℝ}
    {A B : ℕ} {e f : ℤ}
    (la : a.length=n) (lb : b.length=n)
    (ha : ∀ i, Holds ⟨(a[i.val]?.getD 0),e⟩ (x i))
    (hb : ∀ i, Holds ⟨(b[i.val]?.getD 0),f⟩ (y i))
    (hc : ∀ i : Fin n, |a[i.val]?.getD 0| ≤ (A:ℤ))
    (hd : ∀ i : Fin n, |b[i.val]?.getD 0| ≤ (B:ℤ)) :
    Holds ⟨Joint104.Literal.Width.quantized a b,
      Joint104.Control.charge n ⟨e,A⟩ ⟨f,B⟩⟩ (∑ i, x i*y i) := by
  let ac : Fin n → Cell := fun i => ⟨a[i.val]?.getD 0,e⟩
  let bc : Fin n → Cell := fun i => ⟨b[i.val]?.getD 0,f⟩
  have h := old_dot_enclosed (a:=ac) (b:=bc) ha hb hc hd (fun _ => le_rfl) (fun _ => le_rfl)
  unfold Joint104.Literal.Width.quantized Joint104.Control.charge
  rw [zip_sum_fin a b n la lb]
  change Holds ⟨(∑ i:Fin n, (a[i.val]?.getD 0)*(b[i.val]?.getD 0))/F,
    1+Old104Semantic.up (cost n A B e f) F⟩ (∑ i, x i*y i)
  exact h

#print axioms zip_sum_fin
#print axioms old_quantized_mem
end Old104Adapter