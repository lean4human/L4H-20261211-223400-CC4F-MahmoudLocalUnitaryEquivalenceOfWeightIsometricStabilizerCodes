import Mathlib

def wishpool_target_prop : Prop :=
  let Label := ZMod 2 × ZMod 2
  let weight := fun {n : ℕ} (word : Fin n → Label) =>
    (Finset.univ.filter fun i => word i ≠ 0).card
  let symplectic := fun {n : ℕ} (u v : Fin n → Label) =>
    Finset.sum Finset.univ fun i => (u i).1 * (v i).2 - (v i).1 * (u i).2
  let pauli := fun (a : Label) =>
    Matrix.of fun (x y : Fin 2) =>
      if x.val = (y.val + ZMod.val a.1) % 2 then
        Complex.I ^ (ZMod.val a.1 * ZMod.val a.2) *
          (-1 : ℂ) ^ (ZMod.val a.2 * y.val)
      else 0
  let tensor := fun {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) =>
    Matrix.of fun (x y : Fin n → Fin 2) => Finset.prod Finset.univ fun i => M i (x i) (y i)
  let fixedSpace := fun {n : ℕ} (C : AddSubgroup (Fin n → Label)) (negative : C → Bool) =>
    {ψ : (Fin n → Fin 2) → ℂ | ∀ c : C,
      Matrix.mulVec (tensor fun i => pauli ((c : Fin n → Label) i)) ψ =
        (if negative c then (-1 : ℂ) else 1) • ψ}
  let locallyUnitary := fun {n : ℕ} (Q R : Set ((Fin n → Fin 2) → ℂ)) =>
    ∃ (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (σ : Equiv.Perm (Fin n)),
      let P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
        Matrix.of fun x y => if y = x ∘ σ then 1 else 0
      let V := tensor fun i => (U i : Matrix (Fin 2) (Fin 2) ℂ)
      Set.image (fun ψ => Matrix.mulVec (V * P) ψ) Q = R
  let monomiallyEquivalent := fun {n : ℕ} (C D : AddSubgroup (Fin n → Label)) =>
    ∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → (Label ≃+ Label)),
      Set.image (fun (u : Fin n → Label) i => τ i (u (π.symm i)))
        (C : Set (Fin n → Label)) = (D : Set (Fin n → Label))
  ∃ (n : ℕ) (C D : AddSubgroup (Fin n → Label)) (negativeC : C → Bool) (negativeD : D → Bool),
    0 < n ∧
    (∀ c₁ c₂ : C, symplectic (c₁ : Fin n → Label) (c₂ : Fin n → Label) = 0) ∧
    (∀ d₁ d₂ : D, symplectic (d₁ : Fin n → Label) (d₂ : Fin n → Label) = 0) ∧
    (∃ ψ ∈ fixedSpace C negativeC, ψ ≠ 0) ∧
    (∃ ψ ∈ fixedSpace D negativeD, ψ ≠ 0) ∧
    (∃ f : C ≃+ D, ∀ c : C, weight (f c : Fin n → Label) = weight (c : Fin n → Label)) ∧
    locallyUnitary (fixedSpace C negativeC) (fixedSpace D negativeD) ∧
    ¬ monomiallyEquivalent C D
