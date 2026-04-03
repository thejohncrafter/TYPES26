
open import OpsNotation
open import HEq
open import Either

open import TT.Syntax
open import TT.Typing
open import TT.HEq
open import TT.Telescope
open import TT.OpsLemmas
open import TT.HeqLemmas

open import TT.Admissibility.Wkn

module TT.Admissibility.Rew where

rew-typ-eqv : {Γ : Ctx} {A B : Typ Γ}             {σ : Rew Γ} (A≡B : Γ ⊢ A ≡ B)     (⊢σ∷ : Γ ⊢ σ ∷rew) → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ]
rew-trm-eqv : {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Rew Γ} (t≡u : Γ ⊢ t ≡ u ∷ A) (⊢σ∷ : Γ ⊢ σ ∷rew) → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ]

instance
  denote-rew-typ-eqv : {Γ : Ctx} {A B : Typ Γ}             {σ : Rew Γ} → OpNotation (Γ ⊢ A ≡ B)     (λ _ → Γ ⊢ σ ∷rew) (λ _ _ → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ])
  _[_] ⦃ denote-rew-typ-eqv ⦄ = rew-typ-eqv
  denote-rew-trm-eqv : {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Rew Γ} → OpNotation (Γ ⊢ t ≡ u ∷ A) (λ _ → Γ ⊢ σ ∷rew) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-rew-trm-eqv ⦄ = rew-trm-eqv

rew-ctx-typing : {Γ : Ctx} {σ : Rew Γ} → Γ ⊢ → Γ ⊢ σ ∷rew → Γ [ σ ] ⊢
rew-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Rew Γ} → Γ ⊢ A → Γ ⊢ σ ∷rew → Γ [ σ ] ⊢ A [ σ ]
rew-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Rew Γ} → Γ ⊢ t ∷ A → Γ ⊢ σ ∷rew → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ]

instance
  denote-rew-ctx-typing : {Γ : Ctx} {σ : Rew Γ} → OpNotation (Γ ⊢) (λ _ → Γ ⊢ σ ∷rew) (λ _ _ → Γ [ σ ] ⊢)
  _[_] ⦃ denote-rew-ctx-typing ⦄ = rew-ctx-typing
  denote-rew-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Rew Γ} → OpNotation (Γ ⊢ A) (λ _ → Γ ⊢ σ ∷rew) (λ _ _ → Γ [ σ ] ⊢ A [ σ ])
  _[_] ⦃ denote-rew-typ-typing ⦄ = rew-typ-typing
  denote-rew-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Rew Γ} → OpNotation (Γ ⊢ t ∷ A) (λ _ → Γ ⊢ σ ∷rew) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-rew-trm-typing ⦄ = rew-trm-typing

rew-typ-eqv {σ = σ} (Π₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F) ⊢σ∷
  rewrite ≡-of-≅ (rew-rew-typ F σ A B 𝟙)
  = Π₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-typ-eqv {σ = σ} (Π₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G) ⊢σ∷
  = Π₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-typ-eqv {σ = σ} (E Γ⊢ t∷ u∷ t≡u) ⊢σ∷ = E (Γ⊢ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

rew-typ-eqv (refl Γ⊢ ⊢A)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ])
rew-typ-eqv (trans Γ⊢ ⊢A ⊢B ⊢C A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
rew-typ-eqv (symm Γ⊢ ⊢A ⊢B A≡B)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

rew-trm-eqv {σ = σ} (β {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷ {B} ⊢B {t} t∷ A≡B) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (sub-rew-trm f σ A t 𝟙))
      (≅-symm (sub-rew-typ F σ A t 𝟙))
      (β (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]))
rew-trm-eqv {σ = σ} (η {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl refl (≅-trm-·
        refl
        (nxt-rew-typ A σ A 𝟙)
        (nxt-rew-typ F σ A (𝟙 , A))
        (nxt-rew-trm f σ A 𝟙)
        (nxt-rew-typ A σ A 𝟙)
        (≅-trm-` refl (nxt-rew-typ A σ A 𝟙) refl))))
      refl
      (η (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ ⊢σ∷ ]))

rew-trm-eqv (refl Γ⊢ ⊢A t∷)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ])
rew-trm-eqv (trans Γ⊢ ⊢A s∷ t∷ u∷ A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (s∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
rew-trm-eqv (symm Γ⊢ ⊢A t∷ u∷ t≡u)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

rew-trm-eqv (conv Γ⊢ ⊢A ⊢B t∷A u∷A t≡u A≡B) ⊢σ∷ = conv (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷A [ ⊢σ∷ ]) (u∷A [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

rew-trm-eqv {σ = σ} (ƛ₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl (rew-rew-typ F σ A B 𝟙) (rew-rew-trm f σ A B 𝟙)))
      refl
      (ƛ₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-trm-eqv {σ = σ} (ƛ₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G f∷) ⊢σ∷
  = ƛ₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-trm-eqv {σ = σ} (ƛ₃ {Γ} Γ⊢ {A} ⊢A ⊢F f∷ g∷ f≡g) ⊢σ∷
  = ƛ₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]) (g∷ [ ⊢σ↑∷ ]) (f≡g [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

rew-trm-eqv {σ = σ} (·₁ {Γ} Γ⊢ {A} {C} ⊢A ⊢C A≡C {F} ⊢F f∷ ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-· refl refl (rew-rew-typ F σ A C 𝟙) refl refl refl))
      (≅-symm (sub-rew-typ F σ _ t 𝟙))
      (·₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡C [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-trm-eqv {σ = σ} (·₂ {Γ} Γ⊢ {A} ⊢A {F} ⊢F ⊢G F≡G f∷ ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-rew-typ F σ _ t 𝟙))
      (·₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-trm-eqv {σ = σ} (·₃ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ g∷ f≡g ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-rew-typ F σ _ t 𝟙))
      (·₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (g∷ [ ⊢σ∷ ]) (f≡g [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-trm-eqv {σ = σ} (·₄ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ ⊢B ⊢D B≡D {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-rew-typ F σ _ t 𝟙))
      (·₄ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢D [ ⊢σ∷ ]) (B≡D [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
rew-trm-eqv {σ = σ} (·₅ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ ⊢B {t} t∷ u∷ t≡u) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-rew-typ F σ _ t 𝟙))
      (·₅ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷rew
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

var-rew-typ-typing : {Γ : Ctx} (v : Var Γ) (σ : Rew Γ) → Γ ⊢ σ ∷rew → Γ [ σ ] ⊢ → Γ [ σ ] ⊢ var-typ (v [ σ ])
var-rew-typ-typing z     (rew {Γ} A B) ([rew] Γ⊢ ⊢A ⊢B _) _
  = ⊢B [ [wkn] Γ⊢ ⊢B ]
var-rew-typ-typing (s v) (rew {Γ} A B) ([rew] Γ⊢ _ ⊢B _) _
  = var-typ-typing v Γ⊢ [ [wkn] Γ⊢ ⊢B ]
var-rew-typ-typing z     (_,_ {Γ} σ A) ([,] _ Γ⊢σ∷rew _) ([,] Γσ⊢ Γσ⊢Aσ)
  = Γσ⊢Aσ [ [wkn] Γσ⊢ Γσ⊢Aσ ]
var-rew-typ-typing (s v) (_,_ {Γ} σ A) ([,] Γ⊢ Γ⊢σ∷rew _) ([,] Γσ⊢ Γσ⊢Aσ)
  = var-rew-typ-typing v σ Γ⊢σ∷rew Γσ⊢ [ [wkn] Γσ⊢ Γσ⊢Aσ ]

var-typ-typing-rew : {Γ : Ctx} (v : Var Γ) (σ : Rew Γ) → Γ ⊢ σ ∷rew → Γ [ σ ] ⊢ → Γ [ σ ] ⊢ var-typ v [ σ ]
var-typ-typing-rew z     (rew {Γ} A B) ([rew] Γ⊢ ⊢A ⊢B _) _
  rewrite ≡-of-≅ (wkn-rew-typ A A B 𝟙)
  = ⊢A [ [wkn] Γ⊢ ⊢B ]
var-typ-typing-rew (s v) (rew {Γ} A B) ([rew] Γ⊢ _ ⊢B _) _
  rewrite ≡-of-≅ (wkn-rew-typ (var-typ v) A B 𝟙)
  = var-typ-typing v Γ⊢ [ [wkn] Γ⊢ ⊢B ]
var-typ-typing-rew z     (_,_ {Γ} σ A) ([,] _ Γ⊢σ∷rew _) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-rew-typ A σ A 𝟙)
  = Γσ⊢Aσ [ [wkn] Γσ⊢ Γσ⊢Aσ ]
var-typ-typing-rew (s v) (_,_ {Γ} σ A) ([,] Γ⊢ Γ⊢σ∷rew _) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-rew-typ (var-typ v) σ A 𝟙)
  = var-typ-typing-rew v σ Γ⊢σ∷rew Γσ⊢ [ [wkn] Γσ⊢ Γσ⊢Aσ ]

rew-var-typ : {Γ : Ctx} (v : Var Γ) (σ : Rew Γ) → (Γ⊢σ∷rew : Γ ⊢ σ ∷rew) → Γ [ σ ] ⊢
            → (          var-typ (v [ σ ]) ≅ var-typ v [ σ ])
            ⊕ (Γ [ σ ] ⊢ var-typ (v [ σ ]) ≡ var-typ v [ σ ])
rew-var-typ z     (rew A B) ([rew] Γ⊢ Γ⊢A Γ⊢B B≡A) _
  rewrite ≡-of-≅ (wkn-rew-typ A A B 𝟙)
  = inr (B≡A [ [wkn] Γ⊢ Γ⊢B ])
rew-var-typ (s v) (rew A B) ([rew] Γ⊢ Γ⊢A Γ⊢B A≡B) _
  rewrite ≡-of-≅ (wkn-rew-typ (var-typ v) A B 𝟙)
  = inl refl
rew-var-typ z     (σ , A) ([,] Γ⊢ Γ⊢σ∷rew Γ⊢A) _
  rewrite ≡-of-≅ (nxt-rew-typ A σ A 𝟙)
  = inl refl
rew-var-typ (s v) (σ , A) ([,] Γ⊢ Γ⊢σ∷rew Γ⊢A) ([,] Γ[σ]⊢ ⊢A[σ])
  rewrite ≡-of-≅ (nxt-rew-typ (var-typ v) σ A 𝟙)
  with rew-var-typ v σ Γ⊢σ∷rew Γ[σ]⊢
...  | inl typv≅A = inl (≅-wkn-typ refl typv≅A refl)
...  | inr typv≡A = inr (typv≡A [ [wkn] Γ[σ]⊢ ⊢A[σ] ])

rew-ctx-typing ([,] Γ⊢ Γ⊢A) ([rew] _ _ Γ⊢B _)   = [,] Γ⊢ Γ⊢B
rew-ctx-typing ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷rew _) = [,] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ])

rew-typ-typing ([Π] Γ⊢ Γ⊢A Γ,A⊢F) Γ⊢σ∷rew = [Π] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷rew Γ⊢A ])
rew-typ-typing ([U] Γ⊢)           Γ⊢σ∷rew = [U] (Γ⊢ [ Γ⊢σ∷rew ])
rew-typ-typing ([E] Γ⊢ Γ⊢t∷U)     Γ⊢σ∷rew = [E] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢t∷U [ Γ⊢σ∷rew ])

rew-trm-typing {σ = σ} (conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B) Γ⊢σ∷rew = conv (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ]) (Γ⊢B [ Γ⊢σ∷rew ]) (Γ⊢t∷A [ Γ⊢σ∷rew ]) (Γ⊢A≡B [ Γ⊢σ∷rew ])
rew-trm-typing {σ = σ} ([`] {Γ} {A} {v} Γ⊢ Γ⊢A Γ⊢typv≡A) Γ⊢σ∷rew
  with rew-var-typ v σ Γ⊢σ∷rew (Γ⊢ [ Γ⊢σ∷rew ])
... | inl typv≅A  = [`] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ]) p
                 where p : Γ [ σ ] ⊢ var-typ (v [ σ ]) ≡ A [ σ ]
                       p rewrite ≡-of-≅ typv≅A = Γ⊢typv≡A [ Γ⊢σ∷rew ]
... | inr typv≡A = [`] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ])
                       (trans (Γ⊢ [ Γ⊢σ∷rew ]) (var-rew-typ-typing v σ Γ⊢σ∷rew (Γ⊢ [ Γ⊢σ∷rew ])) (var-typ-typing-rew v σ Γ⊢σ∷rew (Γ⊢ [ Γ⊢σ∷rew ])) (Γ⊢A [ Γ⊢σ∷rew ]) typv≡A (Γ⊢typv≡A [ Γ⊢σ∷rew ]))
rew-trm-typing ([ƛ] Γ⊢ Γ⊢A Γ,A⊢F Γ,A⊢f∷F) Γ⊢σ∷rew = [ƛ] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷rew Γ⊢A ]) (Γ,A⊢f∷F [ [,] Γ⊢ Γ⊢σ∷rew Γ⊢A ])
rew-trm-typing {_} {_} {_} {σ} ([·] {Γ} {A} {F} {f} {B} {t} Γ⊢ Γ⊢A Γ,A⊢F Γ⊢f∷ΠAF Γ⊢B Γ⊢t∷B Γ⊢A≡B) Γ⊢σ∷rew
  rewrite ≡-of-≅ (sub-rew-typ F σ A t 𝟙)
  = [·] (Γ⊢ [ Γ⊢σ∷rew ]) (Γ⊢A [ Γ⊢σ∷rew ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷rew Γ⊢A ] ) (Γ⊢f∷ΠAF [ Γ⊢σ∷rew ]) (Γ⊢B [ Γ⊢σ∷rew ]) (Γ⊢t∷B [ Γ⊢σ∷rew ]) (Γ⊢A≡B [ Γ⊢σ∷rew ])
