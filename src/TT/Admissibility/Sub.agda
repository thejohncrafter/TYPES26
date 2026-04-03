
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

module TT.Admissibility.Sub where

sub-typ-eqv : {Γ : Ctx} {A B : Typ Γ}             {σ : Sub Γ} (A≡B : Γ ⊢ A ≡ B)     (⊢σ∷ : Γ ⊢ σ ∷sub) → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ]
sub-trm-eqv : {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Sub Γ} (t≡u : Γ ⊢ t ≡ u ∷ A) (⊢σ∷ : Γ ⊢ σ ∷sub) → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ]

instance
  denote-sub-typ-eqv : {Γ : Ctx} {A B : Typ Γ}             {σ : Sub Γ} → OpNotation (Γ ⊢ A ≡ B)     (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ])
  _[_] ⦃ denote-sub-typ-eqv ⦄ = sub-typ-eqv
  denote-sub-trm-eqv : {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Sub Γ} → OpNotation (Γ ⊢ t ≡ u ∷ A) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-sub-trm-eqv ⦄ = sub-trm-eqv

sub-ctx-typing : {Γ : Ctx} {σ : Sub Γ} → Γ ⊢ → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢
sub-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Sub Γ} → Γ ⊢ A → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ A [ σ ]
sub-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Sub Γ} → Γ ⊢ t ∷ A → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ]

instance
  denote-sub-ctx-typing : {Γ : Ctx} {σ : Sub Γ} → OpNotation (Γ ⊢) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢)
  _[_] ⦃ denote-sub-ctx-typing ⦄ = sub-ctx-typing
  denote-sub-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Sub Γ} → OpNotation (Γ ⊢ A) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢ A [ σ ])
  _[_] ⦃ denote-sub-typ-typing ⦄ = sub-typ-typing
  denote-sub-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Sub Γ} → OpNotation (Γ ⊢ t ∷ A) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-sub-trm-typing ⦄ = sub-trm-typing

sub-typ-eqv {σ = σ} (Π₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F) ⊢σ∷
  rewrite ≡-of-≅ (rew-sub-typ F σ A B 𝟙)
  = Π₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-typ-eqv {σ = σ} (Π₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G) ⊢σ∷
  = Π₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-typ-eqv {σ = σ} (E Γ⊢ t∷ u∷ t≡u) ⊢σ∷ = E (Γ⊢ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

sub-typ-eqv (refl Γ⊢ ⊢A)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ])
sub-typ-eqv (trans Γ⊢ ⊢A ⊢B ⊢C A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
sub-typ-eqv (symm Γ⊢ ⊢A ⊢B A≡B)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

sub-trm-eqv {σ = σ} (β {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷ {B} ⊢B {t} t∷ A≡B) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (sub-sub-trm f σ A t 𝟙))
      (≅-symm (sub-sub-typ F σ A t 𝟙))
      (β (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]))
sub-trm-eqv {σ = σ} (η {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl refl (≅-trm-·
        refl
        (nxt-sub-typ A σ A 𝟙)
        (nxt-sub-typ F σ A (𝟙 , A))
        (nxt-sub-trm f σ A 𝟙)
        (nxt-sub-typ A σ A 𝟙)
        (≅-trm-` refl (nxt-sub-typ A σ A 𝟙) refl))))
      refl
      (η (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ ⊢σ∷ ]))

sub-trm-eqv (refl Γ⊢ ⊢A t∷)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ])
sub-trm-eqv (trans Γ⊢ ⊢A s∷ t∷ u∷ A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (s∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
sub-trm-eqv (symm Γ⊢ ⊢A t∷ u∷ t≡u)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

sub-trm-eqv (conv Γ⊢ ⊢A ⊢B t∷A u∷A t≡u A≡B) ⊢σ∷ = conv (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷A [ ⊢σ∷ ]) (u∷A [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

sub-trm-eqv {σ = σ} (ƛ₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl (rew-sub-typ F σ A B 𝟙) (rew-sub-trm f σ A B 𝟙)))
      refl
      (ƛ₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-trm-eqv {σ = σ} (ƛ₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G f∷) ⊢σ∷
  = ƛ₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-trm-eqv {σ = σ} (ƛ₃ {Γ} Γ⊢ {A} ⊢A ⊢F f∷ g∷ f≡g) ⊢σ∷
  = ƛ₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]) (g∷ [ ⊢σ↑∷ ]) (f≡g [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

sub-trm-eqv {σ = σ} (·₁ {Γ} Γ⊢ {A} {C} ⊢A ⊢C A≡C {F} ⊢F f∷ ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-· refl refl (rew-sub-typ F σ A C 𝟙) refl refl refl))
      (≅-symm (sub-sub-typ F σ _ t 𝟙))
      (·₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡C [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-trm-eqv {σ = σ} (·₂ {Γ} Γ⊢ {A} ⊢A {F} ⊢F ⊢G F≡G f∷ ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-sub-typ F σ _ t 𝟙))
      (·₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-trm-eqv {σ = σ} (·₃ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ g∷ f≡g ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-sub-typ F σ _ t 𝟙))
      (·₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (g∷ [ ⊢σ∷ ]) (f≡g [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-trm-eqv {σ = σ} (·₄ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ ⊢B ⊢D B≡D {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-sub-typ F σ _ t 𝟙))
      (·₄ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢D [ ⊢σ∷ ]) (B≡D [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
sub-trm-eqv {σ = σ} (·₅ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ ⊢B {t} t∷ u∷ t≡u) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-sub-typ F σ _ t 𝟙))
      (·₅ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷sub
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

data Var⊕Trm-Typing {Γ : Ctx} (A : Typ Γ) : (x : Var Γ ⊕ Trm Γ) → Set where
  inl : {v : Var Γ} → var-typ v ≅ A → Var⊕Trm-Typing A (inl v)
  inr : {t : Trm Γ} → Γ ⊢ t ∷ A     → Var⊕Trm-Typing A (inr t)

wkn-var⊕trm-typing : {Γ : Ctx} {A : Typ Γ} {x : Var Γ ⊕ Trm Γ} {σ : Wkn Γ} (Γ⊢x∷A : Var⊕Trm-Typing A x) (Γ⊢σ∷wkn : Γ ⊢ σ ∷wkn) → Var⊕Trm-Typing (A [ σ ]) (x [ σ ])
wkn-var⊕trm-typing {Γ} {A} {_} {σ} (inl {v} refl) Γ⊢σ∷wkn = inl (≅-symm (wkn-var-typ v σ))
wkn-var⊕trm-typing (inr Γ⊢t∷A)  Γ⊢σ∷wkn = inr (Γ⊢t∷A [ Γ⊢σ∷wkn ])

instance
  denote-wkn-var⊕trm-typing : {Γ : Ctx} {A : Typ Γ} {x : Var Γ ⊕ Trm Γ} {σ : Wkn Γ} → OpNotation (Var⊕Trm-Typing A x) (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Var⊕Trm-Typing (A [ σ ]) (x [ σ ]))
  _[_] ⦃ denote-wkn-var⊕trm-typing ⦄ = wkn-var⊕trm-typing

var-typ-typing-sub : {Γ : Ctx} (v : Var Γ) (σ : Sub Γ) → Γ ⊢ → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ → Γ [ σ ] ⊢ var-typ v [ σ ]
var-typ-typing-sub z     (sub {Γ} {A} t) ([,] Γ⊢ Γ⊢A) ([sub] _ _ Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ A A t 𝟙)
  = Γ⊢A
var-typ-typing-sub (s v) (sub {Γ} {A} t) ([,] Γ⊢ Γ⊢A) ([sub] _ _ Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ (var-typ v) A t 𝟙)
  = var-typ-typing v Γ⊢
var-typ-typing-sub z     (_,_ {Γ} σ A)   ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷sub _) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ A σ A 𝟙)
  = Γσ⊢Aσ [ [wkn] Γσ⊢ Γσ⊢Aσ ]
var-typ-typing-sub (s v) (_,_ {Γ} σ A)   ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷sub _) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ (var-typ v) σ A 𝟙)
  = var-typ-typing-sub v σ Γ⊢ Γ⊢σ∷sub Γσ⊢ [ [wkn] Γσ⊢ Γσ⊢Aσ ]

sub-var-typing : {Γ : Ctx} (v : Var Γ) (σ : Sub Γ) → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ → Var⊕Trm-Typing (var-typ v [ σ ]) (v [ σ ])
sub-var-typing  z         (sub {Γ} {A} t) ([sub] Γ⊢ Γ⊢A Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ A A t 𝟙)
  = inr Γ⊢t∷A
sub-var-typing  (s v)     (sub {Γ} {A} t) ([sub] Γ⊢ Γ⊢A Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ (var-typ v) A t 𝟙)
  = inl refl
sub-var-typing  z         (_,_ {Γ} σ A)   ([,]   Γ⊢ Γ⊢σ∷sub Γ⊢A) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ A σ A 𝟙)
  = inl refl
sub-var-typing  (s {Γ} v) (σ , A)         ([,]   Γ⊢ Γ⊢σ∷sub Γ⊢A) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ (var-typ v) σ A 𝟙)
  = sub-var-typing v σ Γ⊢σ∷sub Γσ⊢ [ [wkn] Γσ⊢ Γσ⊢Aσ ]

trm-of-var⊕trm-typing : {Γ : Ctx} {A B : Typ Γ} {x : Var Γ ⊕ Trm Γ} → Γ ⊢ → Γ ⊢ A → Γ ⊢ B → Var⊕Trm-Typing A x → Γ ⊢ A ≡ B → Γ ⊢ trm-of-var⊕trm B x ∷ B
trm-of-var⊕trm-typing Γ⊢ Γ⊢A Γ⊢B (inl refl) Γ⊢A≡B = [`] Γ⊢ Γ⊢B Γ⊢A≡B
trm-of-var⊕trm-typing Γ⊢ Γ⊢A Γ⊢B (inr Γ⊢t∷A)  Γ⊢A≡B = conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B

sub-ctx-typing ([,] Γ⊢ Γ⊢A) ([sub] _ _ Γ⊢t∷A)   = Γ⊢
sub-ctx-typing ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷sub _) = [,] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ])

sub-typ-typing ([Π] Γ⊢ Γ⊢A Γ,A⊢F) Γ⊢σ∷sub = [Π] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ])
sub-typ-typing ([U] Γ⊢)           Γ⊢σ∷sub = [U] (Γ⊢ [ Γ⊢σ∷sub ])
sub-typ-typing ([E] Γ⊢ Γ⊢t∷U)     Γ⊢σ∷sub = [E] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢t∷U [ Γ⊢σ∷sub ])

sub-trm-typing {σ = σ} (conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B) Γ⊢σ∷sub = conv (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ⊢B [ Γ⊢σ∷sub ]) (Γ⊢t∷A [ Γ⊢σ∷sub ]) (Γ⊢A≡B [ Γ⊢σ∷sub ])
sub-trm-typing {σ = σ} ([`] {Γ} {A} {v} Γ⊢ Γ⊢A Γ⊢typv≡A) Γ⊢σ∷sub = trm-of-var⊕trm-typing (Γ⊢ [ Γ⊢σ∷sub ]) (var-typ-typing-sub v σ Γ⊢ Γ⊢σ∷sub (Γ⊢ [ Γ⊢σ∷sub ])) (Γ⊢A [ Γ⊢σ∷sub ]) (sub-var-typing v σ Γ⊢σ∷sub (Γ⊢ [ Γ⊢σ∷sub ])) (Γ⊢typv≡A [ Γ⊢σ∷sub ])
sub-trm-typing ([ƛ] Γ⊢ Γ⊢A Γ,A⊢F Γ,A⊢f∷F) Γ⊢σ∷sub = [ƛ] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ]) (Γ,A⊢f∷F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ])
sub-trm-typing {_} {_} {_} {σ} ([·] {Γ} {A} {F} {f} {B} {t} Γ⊢ Γ⊢A Γ,A⊢F Γ⊢f∷ΠAF Γ⊢B Γ⊢t∷B Γ⊢A≡B) Γ⊢σ∷sub
  rewrite ≡-of-≅ (sub-sub-typ F σ A t 𝟙)
  = [·] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ] ) (Γ⊢f∷ΠAF [ Γ⊢σ∷sub ]) (Γ⊢B [ Γ⊢σ∷sub ]) (Γ⊢t∷B [ Γ⊢σ∷sub ]) (Γ⊢A≡B [ Γ⊢σ∷sub ])
